import Mathlib
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms

-- Reduce moments of polynomials with different weights for the two variables.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

inductive Low (m M T : ℕ) : (ℝ → ℝ → ℝ) → Prop where
  | term (c : ℝ) (i j : ℕ) (h : m*i+M*j ≤ T) :
    Low m M T (fun x y => c*x^i*y^j)
  | add {P Q : ℝ → ℝ → ℝ} (h : Low m M T P) (g : Low m M T Q) :
    Low m M T (fun x y => P x y + Q x y)

namespace Low

lemma mono (h : Low m M T P) (ht : T ≤ R) : Low m M R P := by
  induction h with
  | term c i j e => exact .term _ _ _ (e.trans ht)
  | add _ _ h g => exact h.add g

lemma const (a : ℝ) : Low m M T (fun _ _ => a) :=
  by simpa using term (m:=m) (M:=M) (T:=T) a 0 0 (by simp)

lemma mul (h : Low m M T P) (g : Low m M R Q) :
    Low m M (T+R) (fun x y => P x y * Q x y) := by
  induction h with
  | term c i j e =>
    induction g with
    | term b u v f =>
      have hh : m*(i+u)+M*(j+v) ≤ T+R := by rw [Nat.mul_add,Nat.mul_add];omega
      convert Low.term (c*b) _ _ hh using 1
      funext x y
      rw [pow_add,pow_add]
      ring
    | add _ _ f g => simpa only [mul_add] using f.add g
  | add _ _ f h => simpa only [add_mul] using f.add h

lemma neg (h : Low m M T P) : Low m M T (fun x y => -P x y) :=
  by simpa using h.mul (const (T:=0) (-1))

lemma sub (h : Low m M T P) (g : Low m M T Q) :
    Low m M T (fun x y => P x y - Q x y) :=
  by simpa only [sub_eq_add_neg] using h.add g.neg

lemma scale (h : Low m M T P) (a : ℝ) : Low m M T (fun x y => a*P x y) :=
  by simpa only [zero_add] using (const (T:=0) a).mul h

lemma pow (h : Low m M T P) (n : ℕ) :
    Low m M (T*n) (fun x y => P x y ^ n) := by
  induction n with
  | zero => simp only [pow_zero];exact const _
  | succ n ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

lemma sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, Low m M T (f i)) :
    Low m M T (fun x y => ∑ i ∈ s, f i x y) := by
  induction s using Finset.induction_on with
  | empty => simp; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih (fun j hj => hf _ (mem_insert_of_mem hj)))

end Low
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma lowX : Low m M m (fun x _ => x) := by
  simpa using Low.term (m:=m) (M:=M) (T:=m) 1 1 0 (by simp)

lemma lowY : Low m M M (fun _ y => y) := by
  simpa using Low.term (m:=m) (M:=M) (T:=M) 1 0 1 (by simp)

lemma Low.prod {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, Low m M T (f i)) :
    Low m M (s.card*T) (fun x y => ∏ i ∈ s, f i x y) := by
  induction s using Finset.induction_on with
  | empty => simp;exact .const _
  | @insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm _ T]
    exact (hf i (mem_insert_self _ _)).mul (ih (fun j hj => hf _ (mem_insert_of_mem hj)))

variable {S : Finset (ℝ × ℝ)} {w : S → ℝ}

def moment (w : S → ℝ) (i j : ℕ) :=
  ∑ r : S, w r * (r.val.1^i * r.val.2^j)

lemma zero_eval (hp : Low m M T P)
    (hw : ∀ i j, m*i+M*j ≤ T → moment w i j = 0) :
    ∑ r : S, w r * P r.val.1 r.val.2 = 0 := by
  induction hp with
  | term c i j h =>
    convert congrArg (fun a => c*a) (hw _ _ h) using 1
    · dsimp only [moment]
      rw [mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      ring
    · simp
  | add _ _ a b => simp only [mul_add,sum_add_distrib,a,b,add_zero]

lemma zero_weight (hw : ∀ i j, moment w i j = 0) : w = 0 := by
  funext p
  let f := fun r : S => fun x y : ℝ => if p.val.1 = r.val.1 then y-r.val.2 else x-r.val.1
  have hf (i : S) : Low 1 1 1 (f i) := by
    unfold f
    by_cases e : p.val.1 = i.val.1
    · simp only [ite_eq_left e];exact lowY.sub (.const _)
    · simp only [ite_eq_right e];exact lowX.sub (.const _)
  have he := zero_eval (Low.prod (univ.erase p) f (fun i _ => hf i))
    (w:=w) (fun i j _ => hw i j)
  rw [sum_eq_single_of_mem p (mem_univ _)] at he
  · refine (mul_eq_zero.mp he).resolve_right (prod_ne_zero_iff.mpr ?_)
    intro i hi
    unfold f
    split
    · rename_i h
      exact sub_ne_zero.mpr (fun e =>
        (mem_erase.mp hi).1 (Subtype.ext (Prod.ext h e)).symm)
    · rename_i h
      exact sub_ne_zero.mpr h
  · intro i _ hi
    rw [prod_eq_zero (mem_erase.mpr ⟨hi,mem_univ _⟩) (by simp [f]),mul_zero]
end LogJets
end

-- Two leading powers bound the number of intersections by the size of a monomial rectangle.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

variable {S : Finset (ℝ × ℝ)} {w : S → ℝ}

lemma reduce_moment (hp : Low m M T P)
    (he : ∀ z ∈ S, z.1 ^ k * z.2 ^ l = P z.1 z.2)
    (h : ∀ a b, m*a+M*b ≤ T + (m*i+M*j) → moment w a b = 0) :
    moment w (k+i) (l+j) = 0 := by
  have ht := zero_eval (hp.mul (Low.term 1 i j (le_refl _))) h
  unfold moment
  refine Eq.trans (sum_congr rfl fun r _ => ?_) ht
  rw [pow_add,pow_add]
  rw [← he r.val r.property]
  ring

lemma extend_moments {u v : ℕ}
    (hP : Low m M T P) (hQ : Low m M R Q)
    (h1 : T < m*u) (h2 : R < M*v)
    (he : ∀ z ∈ S, z.1^u = P z.1 z.2) (hf : ∀ z ∈ S, z.2^v = Q z.1 z.2)
    (hw : ∀ i < u, ∀ j < v, moment w i j = 0) : ∀ i j, moment w i j = 0 := by
  intro i j
  induction hn : m*i+M*j using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    by_cases hi : u ≤ i
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.mul_add] at hn
      have ht := reduce_moment (i:=i) (j:=j) (k:=u) (l:=0) (w:=w) hP
        (fun z hz => by simpa using he z hz)
        (fun a b hab => ih (m*a+M*b) (by omega) a b rfl)
      simpa using ht
    by_cases hj : v ≤ j
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [Nat.mul_add] at hn
      have ht := reduce_moment (i:=i) (j:=j) (k:=0) (l:=v) (w:=w) hQ
        (fun z hz => by simpa using hf z hz)
        (fun a b hab => ih (m*a+M*b) (by omega) a b rfl)
      simpa using ht
    exact hw i (by omega) j (by omega)

def mat (S : Finset (ℝ × ℝ)) (u v : ℕ) :
    (S → ℝ) →ₗ[ℝ] ((Fin u × Fin v) → ℝ) where
  toFun w p := moment w p.1 p.2
  map_add' a b := by funext p; simp [moment,add_mul,sum_add_distrib]
  map_smul' r a := by funext p; simp [moment,mul_sum,mul_assoc]

lemma bezout {u v : ℕ}
    (hP : Low m M T P) (hQ : Low m M R Q)
    (h1 : T < m*u) (h2 : R < M*v)
    (he : ∀ z ∈ S, z.1^u = P z.1 z.2) (hf : ∀ z ∈ S, z.2^v = Q z.1 z.2) :
    S.card ≤ u*v := by
  have hi : Function.Injective (mat S u v) := by
    intro a b e
    have hz : mat S u v (a-b) = 0 := by rw [map_sub,e,sub_self]
    exact sub_eq_zero.mp (zero_weight (extend_moments hP hQ h1 h2 he hf (by
      intro i hi j hj
      exact congrFun hz (⟨i,hi⟩,⟨j,hj⟩))))
  simpa using LinearMap.finrank_le_finrank_of_injective hi
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

def dx (P : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun t => P t y) x

lemma Low.diff (h : Low m M T P) (x y : ℝ) :
    HasDerivAt (fun t => P t y) (dx P x y) x := by
  induction h with
  | term c i j _ =>
    exact (((hasDerivAt_pow i x).const_mul c).mul_const (y^j)).differentiableAt.hasDerivAt
  | add _ _ a b => exact (a.add b).differentiableAt.hasDerivAt

lemma Low.dx (h : Low m M T P) : Low m M T (LogJets.dx P) := by
  induction h with
  | term c i j he =>
    have hle : m*(i-1)+M*j ≤ T := by
      have := Nat.mul_le_mul_left m (Nat.sub_le i 1)
      omega
    convert Low.term (c*i) _ _ hle using 1
    funext x y
    rw [LogJets.dx,(((hasDerivAt_pow i x).const_mul c).mul_const (y^j)).deriv]
    ring
  | add hp hq a b =>
    convert a.add b using 1
    funext x y
    exact ((hp.diff x y).add (hq.diff x y)).deriv

lemma Low.cont (h : Low m M T P) : Continuous (fun p : ℝ × ℝ => P p.1 p.2) := by
  induction h with
  | term _ _ _ _ => fun_prop
  | add _ _ a b => exact a.add b

lemma Low.comp (hp : Low m M T P) (hf : Low m M m F) (hg : Low m M M G) :
    Low m M T (fun x y => P (F x y) (G x y)) := by
  induction hp with
  | term c i j he =>
    simpa [mul_assoc] using (((hf.pow i).mul (hg.pow j)).scale c).mono he
  | add _ _ a b => exact a.add b

lemma finite_bound {ι : Type} {s : Set ι} (h : ∀ t : Finset ι, ↑t ⊆ s → t.card ≤ d) :
    ∃ U : Finset ι, U.card ≤ d ∧ ∀ x ∈ s, x ∈ U := by
  have hs : s.Finite := by
    by_contra hi
    obtain ⟨t,ht,hc⟩ := Set.Infinite.exists_subset_card_eq hi (d+1)
    have := h _ ht
    omega
  exact ⟨hs.toFinset,h _ (by simp),by simp⟩
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

def Cap (S : Set (ℝ × ℝ)) (n : ℕ) :=
  ∃ U : Finset (ℝ × ℝ), U.card ≤ n ∧ ∀ z ∈ S, z ∈ U

def leadX (m M u : ℕ) (S : Set (ℝ × ℝ)) :=
  ∃ (T : ℕ) (P : ℝ → ℝ → ℝ), Low m M T P ∧ T < m*u ∧
    ∀ z ∈ S, z.1^u = P z.1 z.2

def leadY (m M v : ℕ) (S : Set (ℝ × ℝ)) :=
  ∃ (T : ℕ) (P : ℝ → ℝ → ℝ), Low m M T P ∧ T < M*v ∧
    ∀ z ∈ S, z.2^v = P z.1 z.2

variable {S : Set (ℝ × ℝ)}

lemma Cap.mono {A : Set (ℝ × ℝ)} (h : Cap S n) (ha : A ⊆ S) (hn : n ≤ N) :
    Cap A N := by
  obtain ⟨U,hu,h⟩ := h
  exact ⟨U,hu.trans hn,fun z hz => h z (ha hz)⟩

lemma cap (hx : leadX m M i S) (hy : leadY m M j S) : Cap S (i*j) := by
  obtain ⟨T,P,hp,ht,e⟩ := hx
  obtain ⟨R,Q,hq,hr,f⟩ := hy
  exact finite_bound (fun _ hs => bezout hp hq ht hr
    (fun z hz => e z (hs hz)) (fun z hz => f z (hs hz)))

lemma byX (hp : Low m M T P) (ht : T < m*i)
    (hc : c ≠ 0) (he : ∀ z ∈ S, c*z.1^i + P z.1 z.2 = 0) :
    leadX m M i S := by
  refine ⟨_,_,hp.scale (-c⁻¹),ht,fun z hz => ?_⟩
  have h := he z hz
  field_simp
  linarith

lemma byY (hp : Low m M T P) (ht : T < M*i)
    (hc : c ≠ 0) (he : ∀ z ∈ S, c*z.2^i + P z.1 z.2 = 0) :
    leadY m M i S := by
  refine ⟨_,_,hp.scale (-c⁻¹),ht,fun z hz => ?_⟩
  have h := he z hz
  field_simp
  linarith

lemma horizontal (hm : 0 < M) (h : leadX m M i S) (y : ℝ) :
    Cap {p ∈ S | p.2=y} i := by
  obtain ⟨T,P,hp,ht,e⟩ := h
  have hx : leadX m M i {p ∈ S | p.2=y} :=
    ⟨_,_,hp,ht,fun z hz => e _ hz.1⟩
  simpa using cap hx (show leadY m M 1 {p ∈ S | p.2=y} from
    ⟨0,_,Low.const y,by simpa using hm,fun _ hz => by rw [pow_one,hz.2]⟩)
end LogJets
end

-- A small polynomial perturbation gives finite exceptional sets without changing any sampled sign.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

def body (P : ℝ → ℝ → ℝ) (a : ℝ) (m M : ℕ) (x y : ℝ) :=
  P x y + a * (x^(16*M) + y^(16*m) + x*y^(16*m-1))

def fstD (P : ℝ → ℝ → ℝ) (a : ℝ) (m M : ℕ) (x y : ℝ) :=
  dx P x y + a * ((16*(M:ℝ))*x^(16*M-1)+ y^(16*m-1))

def sndD (P : ℝ → ℝ → ℝ) (a : ℝ) (M : ℕ) (x y : ℝ) :=
  dx (dx P) x y + a * (16*(M:ℝ))* (16*(M:ℝ)-1)*x^(16*M-2)

def Curve (P : ℝ → ℝ → ℝ) (a c : ℝ) (m M : ℕ) (x y : ℝ) :=
  body P a m M x y + c

structure Fit (P : ℝ → ℝ → ℝ) (a : ℝ) (m M : ℕ) : Prop where
  part : Low m M (4*m*M) P
  small : 0 < m
  large : 2*m ≤ M
  nz : a ≠ 0

namespace Fit

lemma pos (h : Fit P a m M) : 0 < M := by have := h.small;have := h.large;omega

lemma first (h : Fit P a m M) (c x y : ℝ) :
    HasDerivAt (fun r => Curve P a c m M r y) (fstD P a m M x y) x := by
  have he := ((hasDerivAt_pow (16*M) x).add_const (y^(16*m))).add
    ((hasDerivAt_id' x).mul_const (y^(16*m-1)))
  simpa [Curve,fstD,body] using ((h.part.diff x y).add (he.const_mul a)).add_const c

lemma second (h : Fit P a m M) (x y : ℝ) :
    HasDerivAt (fun r => fstD P a m M r y) (sndD P a M x y) x := by
  have he := ((((hasDerivAt_pow (16*M-1) x).const_mul (16*(M:ℝ))).add_const
    (y^(16*m-1))).const_mul a)
  have hn : 1 ≤ 16*M := by have := h.pos; omega
  convert (h.part.dx.diff x y).add he using 1
  · rfl
  unfold sndD
  rw [Nat.cast_sub hn,Nat.sub_sub]
  push_cast
  ring

lemma ct (h : Fit P a m M) (c : ℝ) :
    Continuous (fun p : ℝ × ℝ => Curve P a c m M p.1 p.2) := by
  have := h.part.cont
  unfold Curve body
  fun_prop

lemma cf (h : Fit P a m M) :
    Continuous (fun p : ℝ × ℝ => fstD P a m M p.1 p.2) := by
  have := h.part.dx.cont
  unfold fstD
  fun_prop

lemma cs (h : Fit P a m M) :
    Continuous (fun p : ℝ × ℝ => sndD P a M p.1 p.2) := by
  have := h.part.dx.dx.cont
  unfold sndD
  fun_prop

end Fit
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

namespace Fit

lemma degs (h : Fit P a m M) :
    4*m*M + m ≤ M*(16*m-1) ∧ M*(16*m-1) < m*(16*M-1) ∧
    4*m*M < m*(16*M-2) ∧ m + M*(16*m-1) < M*(16*m) ∧ m < M := by
  have hm := h.small
  have hg := h.large
  have hmM : m ≤ m*M := Nat.le_mul_of_pos_right _ h.pos
  have hMm : M ≤ m*M := Nat.le_mul_of_pos_left _ hm
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
  simp only [mul_one,show M*(16*m)=16*(m*M) by ring,
    show m*(16*M)=16*(m*M) by ring,show 4*m*M=4*(m*M) by ring]
  omega

variable {S : Set (ℝ × ℝ)}

lemma lead (h : Fit P a m M) (hs : ∀ z ∈ S, fstD P a m M z.1 z.2 = 0) :
    leadX m M (16*M-1) S := by
  have hp := (h.part.dx.mono ((Nat.le_add_right _ _).trans h.degs.1)).add
    ((lowY.pow (16*m-1)).scale a)
  have := h.pos
  have := h.nz
  refine byX hp h.degs.2.1 (show a*(16*(M:ℝ)) ≠ 0 by positivity) ?_
  intro z hz
  have e := hs z hz
  unfold fstD at e
  linarith

lemma lead2 (h : Fit P a m M) (hs : ∀ z ∈ S, sndD P a M z.1 z.2 = 0) :
    leadX m M (16*M-2) S := by
  have hp : 1 ≤ (M:ℝ) := by exact_mod_cast h.pos
  have := h.nz
  have h1 : 0 < 16*(M:ℝ)-1 := by linarith
  refine byX h.part.dx.dx h.degs.2.2.1
    (show a*(16*(M:ℝ))*(16*(M:ℝ)-1) ≠ 0 by positivity) ?_
  intro z hz
  rw [add_comm]
  exact hs z hz

lemma lead12 (h : Fit P a m M) (hs : ∀ z ∈ S, fstD P a m M z.1 z.2 = 0)
    (hs' : ∀ z ∈ S, sndD P a M z.1 z.2 = 0) :
    leadY m M (16*m-1) S := by
  have hp : 1 ≤ (M:ℝ) := by exact_mod_cast h.pos
  have := h.nz
  have h1 : 0 < 16*(M:ℝ)-1 := by linarith
  have hdeg : m+4*m*M < M*(16*m-1) := by
    have hMm : M ≤ m*M := Nat.le_mul_of_pos_left _ h.small
    have h2 := h.degs.2.2.2.2
    rw [Nat.mul_sub,show M*(16*m)=16*(m*M) by ring,show 4*m*M=4*(m*M) by ring]
    omega
  refine byY (((h.part.dx.scale (16*(M:ℝ)-1)).mono (Nat.le_add_left _ _)).sub
    (lowX.mul h.part.dx.dx)) hdeg (show a*(16*(M:ℝ)-1) ≠ 0 by positivity) ?_
  intro z hz
  have e := hs z hz
  have f := hs' z hz
  unfold fstD at e
  unfold sndD at f
  have he : z.1^(16*M-1)=z.1*z.1^(16*M-2) := by
    rw [← pow_succ',show 16*M-2+1=16*M-1 by have := h.pos; omega]
  rw [he] at e
  linear_combination (16*(M:ℝ)-1)*e - z.1*f

end Fit
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

namespace Fit

lemma bad (h : Fit P a m M) : Cap {z : ℝ × ℝ | fstD P a m M z.1 z.2 = 0 ∧
    sndD P a M z.1 z.2 = 0} ((16*M-2)*(16*m-1)) :=
  cap (h.lead2 (fun _ hz => hz.2)) (h.lead12 (fun _ hz => hz.1) (fun _ hz => hz.2))

lemma critical (h : Fit P a m M) (c : ℝ) : Cap {z : ℝ × ℝ | Curve P a c m M z.1 z.2 = 0 ∧
    fstD P a m M z.1 z.2 = 0} ((16*M-1)*(16*m)) := by
  refine cap (h.lead (fun _ hz => hz.2)) ?_
  have hdeg : m + 4*m*M ≤ m + M*(16*m-1) :=
    Nat.add_le_add_left ((Nat.le_add_right _ _).trans h.degs.1) _
  have hr := h.pos
  have := h.nz
  refine byY (((lowX.mul (lowY.pow (16*m-1))).scale (a*(16*(M:ℝ)-1))).add
    ((((h.part.add (Low.const c)).scale (16*(M:ℝ))).mono
      ((Nat.le_add_left _ _).trans hdeg)).sub ((lowX.mul h.part.dx).mono hdeg)))
    h.degs.2.2.2.1 (show a*(16*(M:ℝ)) ≠ 0 by positivity) ?_
  rintro z ⟨e,f⟩
  unfold Curve body at e
  unfold fstD at f
  have he : z.1^(16*M)=z.1*z.1^(16*M-1) := by
    rw [← pow_succ',show 16*M-1+1=16*M by omega]
  rw [he] at e
  linear_combination (16*(M:ℝ))*e - z.1*f

lemma vertical (h : Fit P a m M) (c t : ℝ) :
    Cap {z : ℝ × ℝ | Curve P a c m M z.1 z.2 = 0 ∧ z.1=t} (16*m) := by
  rw [← one_mul (16*m)]
  apply cap (show leadX m M 1 _ from
    ⟨0,_,Low.const t,by simpa using h.small,fun _ hz => by rw [pow_one,hz.2]⟩)
  refine byY ((((h.part.comp (Low.const t) lowY).add
    (Low.const (a*t^(16*M)+c))).mono ((Nat.le_add_right _ _).trans h.degs.1)).add
    ((lowY.pow (16*m-1)).scale (a*t))) ((Nat.le_add_left _ _).trans_lt h.degs.2.2.2.1)
      h.nz ?_
  rintro z ⟨e,f⟩
  unfold Curve body at e
  rw [f] at e
  linarith

end Fit
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma Fit.graph (h : Fit P a m M) (c : ℝ) (hg : Low m M m G) :
    Cap {z : ℝ × ℝ | Curve P a c m M z.1 z.2 = 0 ∧ z.2=G z.1 z.2} (16*M) := by
  have hl := h.degs.2.2.2.2
  have hd := h.degs.2.2.1
  have hi : m + m*(16*m-1) = m*(16*m) := by
    rw [Nat.mul_sub]
    have := h.small
    have : m ≤ m*(16*m) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hn : m*(16*m) < m*(16*M) := Nat.mul_lt_mul_of_pos_left (by omega) h.small
  have hd' : 4*m*M < m*(16*M) :=
    hd.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hs := ((h.part.comp lowX (hg.mono hl.le)).add (Low.const c)).mono
    (le_max_left (4*m*M) (m*(16*m)))
  have hy := (((hg.pow (16*m)).add ((lowX.mul (hg.pow (16*m-1))).mono hi.le)).scale a).mono
    (le_max_right (4*m*M) (m*(16*m)))
  rw [← mul_one (16*M)]
  refine cap (byX (hs.add hy) (max_lt hd' hn) h.nz ?_)
    (show leadY m M 1 _ from ⟨_,_,hg,by simpa using hl,fun _ hz => by rw [pow_one];exact hz.2⟩)
  rintro z ⟨e,f⟩
  unfold Curve body at e
  rw [f] at e
  linarith

structure Regular (P Q F : ℝ → ℝ → ℝ) (m M : ℕ) : Prop where
  ct : Continuous (fun p : ℝ × ℝ => P p.1 p.2)
  cf : Continuous (fun p : ℝ × ℝ => Q p.1 p.2)
  cs : Continuous (fun p : ℝ × ℝ => F p.1 p.2)
  first : ∀ x y, HasDerivAt (fun r => P r y) (Q x y) x
  second : ∀ x y, HasDerivAt (fun r => Q r y) (F x y) x
  simple : ∀ x y, P x y = 0 → Q x y = 0 → F x y ≠ 0
  critical : Cap {z : ℝ × ℝ | P z.1 z.2 = 0 ∧ Q z.1 z.2 = 0} ((16*M-1)*(16*m))
  vertical : ∀ t, Cap {z : ℝ × ℝ | P z.1 z.2 = 0 ∧ z.1=t} (16*m)
  slant : ∀ t, Cap {z : ℝ × ℝ | P z.1 z.2 = 0 ∧ z.2=z.1+t} (16*M)
  horizontal : ∀ t, Cap {z : ℝ × ℝ | P z.1 z.2 = 0 ∧ z.2=t} (16*M)
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma perturb {ι : Type} (D : Finset ι) (X Y W : ι → ℝ)
    (hp : Low m M (4*m*M) P) (hm : 0 < m) (hM : 2*m ≤ M)
    (he : ∀ i ∈ D, 0 < W i * P (X i) (Y i)) :
    ∃ A B C, Regular A B C m M ∧ ∀ i ∈ D, 0 < W i * A (X i) (Y i) := by
  have ha : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i ∈ D, 0 < W i * body P a m M (X i) (Y i) := by
    refine (eventually_all_finset D).mpr fun i hi => ?_
    have hc : Continuous (fun a => W i * body P a m M (X i) (Y i)) := by
      unfold body; fun_prop
    exact hc.continuousWithinAt.eventually (lt_mem_nhds (by simpa [body] using he i hi))
  obtain ⟨a,ha,ha'⟩ := (ha.and self_mem_nhdsWithin).exists
  have hf : Fit P a m M := ⟨hp,hm,hM,ne_of_gt ha'⟩
  obtain ⟨U,_,hu⟩ := hf.bad
  have hb : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i ∈ D, 0 < W i * Curve P a c m M (X i) (Y i) := by
    refine (eventually_all_finset D).mpr fun i hi => ?_
    have hc : Continuous (fun c => W i * Curve P a c m M (X i) (Y i)) := by
      unfold Curve; fun_prop
    exact hc.continuousWithinAt.eventually (lt_mem_nhds (by simpa [Curve] using ha i hi))
  have hu' : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ z ∈ U, Curve P a c m M z.1 z.2 ≠ 0 := by
    refine (eventually_all_finset U).mpr fun z _ => ?_
    by_cases h : body P a m M z.1 z.2 = 0
    · filter_upwards [self_mem_nhdsWithin] with c hc
      simpa [Curve,h] using (ne_of_gt (show 0 < c from hc))
    have hc : Continuous (fun c => Curve P a c m M z.1 z.2) := by unfold Curve;fun_prop
    exact hc.continuousWithinAt.eventually (eventually_ne_nhds (by simpa [Curve] using h))
  obtain ⟨c,hi,hu'⟩ := (hb.and hu').exists
  refine ⟨_,_,_,⟨hf.ct c,hf.cf,hf.cs,hf.first c,hf.second,?_,hf.critical c,
    hf.vertical c,fun t => hf.graph c (lowX.add (Low.const t)),fun t => hf.graph c (Low.const t)⟩,hi⟩
  exact fun x y hx hy hz => hu' (x,y) (hu _ ⟨hy,hz⟩) hx
end LogJets
end

-- On each horizontal line the local multiplicity bound is one or two, by Rolle.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma rolle {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hab : a < b) (ha : f a = 0) (hb : f b = 0) :
    ∃ c ∈ Set.Ioo a b, g c = 0 :=
  exists_hasDerivAt_eq_zero hab (continuous_iff_continuousAt.mpr
    (fun x => (h x).continuousAt)).continuousOn (ha.trans hb.symm) (fun x _ => h x)

lemma cap1 {f g : ℝ → ℝ} {S : Finset ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (hf : ∀ x ∈ S, x ∈ Set.Ioo a b ∧ f x = 0)
    (hg : ∀ x ∈ Set.Ioo a b, g x ≠ 0) : S.card ≤ 1 := by
  have H : ∀ x ∈ S, ∀ y ∈ S, x < y → False := by
    intro x hx y hy hxy
    obtain ⟨z,hz,e⟩ := rolle h hxy (hf x hx).2 (hf y hy).2
    exact hg z ⟨(hf x hx).1.1.trans hz.1,hz.2.trans (hf y hy).1.2⟩ e
  by_contra! hs
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hs
  exact hne.lt_or_gt.elim (H x hx y hy) (H y hy x hx)

lemma cap2 {f g u : ℝ → ℝ} {S : Finset ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    (h' : ∀ x, HasDerivAt g (u x) x)
    (hf : ∀ x ∈ S, x ∈ Set.Ioo a b ∧ f x = 0)
    (hg : ∀ x ∈ Set.Ioo a b, u x ≠ 0) : S.card ≤ 2 := by
  by_contra! hs
  have hn : S.Nonempty := card_pos.mp (by omega)
  let x := S.min' hn
  let y := S.max' hn
  have hh : ¬S ⊆ {x,y} := by
    intro hsub
    have he := (card_le_card hsub).trans (card_insert_le x {y})
    simp only [card_singleton] at he
    omega
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hh
  simp at hz'
  have h1 : x < z := lt_of_le_of_ne (min'_le _ _ hz) (Ne.symm hz'.1)
  have h2 : z < y := lt_of_le_of_ne (le_max' _ _ hz) hz'.2
  have hx := hf x (min'_mem _ _)
  have hy := hf y (max'_mem _ _)
  obtain ⟨r,hr,er⟩ := rolle h h1 hx.2 (hf z hz).2
  obtain ⟨s,hs,es⟩ := rolle h h2 (hf z hz).2 hy.2
  obtain ⟨t,ht,et⟩ := rolle h' (hr.2.trans hs.1) er es
  exact hg t ⟨(hx.1.1.trans hr.1).trans ht.1,(ht.2.trans hs.2).trans hy.1.2⟩ et
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

def Inside (a b x t : ℝ) := a ≤ x ∧ x ≤ a+2 ∧ t ≤ x-a+b

def Good (Q : ℝ → ℝ → ℝ) (a b x t : ℝ) :=
  a < x ∧ x < a+2 ∧ t < x-a+b ∧ Q x t ≠ 0

lemma Good.inside (h : Good Q a b x t) : Inside a b x t :=
  ⟨h.1.le,h.2.1.le,h.2.2.1.le⟩

namespace Regular

def roots (h : Regular P Q F m M) (a b t : ℝ) : Finset ℝ :=
  ((h.horizontal t).choose.image Prod.fst).filter (fun x => P x t = 0 ∧ Inside a b x t)

def live (h : Regular P Q F m M) (a b t : ℝ) :=
  (h.roots a b t).filter (fun x => Good Q a b x t)

def idle (h : Regular P Q F m M) (a b t : ℝ) :=
  (h.roots a b t).filter (fun x => ¬Good Q a b x t)

variable (h : Regular P Q F m M)

lemma mem_roots : x ∈ h.roots a b t ↔ P x t = 0 ∧ Inside a b x t := by
  rw [roots,mem_filter]
  refine and_iff_right_of_imp fun hx => ?_
  exact mem_image.mpr ⟨(x,t),(h.horizontal t).choose_spec.2 _ ⟨hx.1,rfl⟩,rfl⟩

lemma mem_live : x ∈ h.live a b t ↔ P x t = 0 ∧ Good Q a b x t := by
  rw [live,mem_filter,h.mem_roots]
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,e.2.inside⟩,e.2⟩⟩

lemma mem_idle : x ∈ h.idle a b t ↔ (P x t = 0 ∧ Inside a b x t) ∧ ¬Good Q a b x t := by
  rw [idle,mem_filter,h.mem_roots]

lemma live_add_idle (a b t : ℝ) :
    (h.live a b t).card + (h.idle a b t).card = (h.roots a b t).card :=
  card_filter_add_card_filter_not ..

include h in
lemma good_open : IsOpen {z : ℝ × ℝ | Good Q a b z.1 z.2} :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_snd ((continuous_fst.sub continuous_const).add continuous_const)).inter
        (isOpen_ne_fun h.cf continuous_const)))

lemma small_open {A : Set (ℝ × ℝ)} (ha : IsOpen A) (hx : (x,t) ∈ A) :
    ∃ ε > 0, ∀ᶠ u in 𝓝 t, ∀ r ∈ Set.Ioo (x-ε) (x+ε), (r,u) ∈ A := by
  obtain ⟨ε,he,hes⟩ := Metric.isOpen_iff.mp ha _ hx
  refine ⟨ε,he,?_⟩
  filter_upwards [Metric.ball_mem_nhds t he] with u hu r hr
  apply hes
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hr.1,hr.2],hu⟩

end Regular
end LogJets
end

-- Compactness gives an upper bound for nearby slices. Simple roots persist by a sign change.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

namespace Regular
variable (h : Regular P Q F m M)

lemma cover {A : Set ℝ} (ha : IsOpen A) (hs : ∀ x ∈ h.roots a b t, x ∈ A) :
    ∀ᶠ u in 𝓝 t, ∀ x ∈ h.roots a b u, x ∈ A := by
  let E := {z : ℝ × ℝ | P z.1 z.2 ≠ 0 ∨ z.1-a+b < z.2 ∨ z.1 ∈ A}
  have he : IsOpen E :=
    (isOpen_ne_fun h.ct continuous_const).union
      ((isOpen_lt ((continuous_fst.sub continuous_const).add continuous_const) continuous_snd).union
        (ha.preimage continuous_fst))
  have hh : Set.Icc a (a+2) ×ˢ ({t} : Set ℝ) ⊆ E := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    change u = t at hu
    subst u
    exact or_iff_not_imp_left.mpr fun e => or_iff_not_imp_left.mpr fun f =>
      hs x (h.mem_roots.mpr ⟨not_ne_iff.mp e,hx.1,hx.2,not_lt.mp f⟩)
  obtain ⟨U,V,_,hv,hU,hV,hUV⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton he hh
  filter_upwards [hv.mem_nhds (hV (Set.mem_singleton t))] with u hu x hx
  obtain ⟨e,l,r,hb⟩ := h.mem_roots.mp hx
  exact ((hUV (show (x,u) ∈ U ×ˢ V from ⟨hU ⟨l,r⟩,hu⟩)).resolve_left
    (not_not.mpr e)).resolve_left (not_lt.mpr hb)

lemma local_cap (hx : x ∈ h.roots a b t) :
    ∃ A : Set ℝ, IsOpen A ∧ x ∈ A ∧ ∀ᶠ u in 𝓝 t,
      ((h.roots a b u).filter (· ∈ A)).card ≤ if Good Q a b x t then 1 else 2 := by
  by_cases hq : Q x t = 0
  · have h0 := h.simple x t (h.mem_roots.mp hx).1 hq
    obtain ⟨ε,he,he'⟩ := small_open (isOpen_ne_fun h.cs continuous_const)
      (x:=x) (t:=t) h0
    refine ⟨_,isOpen_Ioo,show x ∈ Set.Ioo (x-ε) (x+ε) from ⟨by linarith,by linarith⟩,?_⟩
    filter_upwards [he'] with u hu
    rw [ite_eq_right (show ¬Good Q a b x t from fun g => g.2.2.2 hq)]
    exact cap2 (fun z => h.first z u) (fun z => h.second z u)
      (by intro z hz; simp only [mem_filter] at hz; exact ⟨hz.2,(h.mem_roots.mp hz.1).1⟩) hu
  obtain ⟨ε,he,he'⟩ := small_open (isOpen_ne_fun h.cf continuous_const)
    (x:=x) (t:=t) hq
  refine ⟨_,isOpen_Ioo,show x ∈ Set.Ioo (x-ε) (x+ε) from ⟨by linarith,by linarith⟩,?_⟩
  filter_upwards [he'] with u hu
  exact (cap1 (fun z => h.first z u)
    (by intro z hz; simp only [mem_filter] at hz; exact ⟨hz.2,(h.mem_roots.mp hz.1).1⟩) hu).trans
      (by split <;> decide)

end Regular
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma Regular.upper (h : Regular P Q F m M) (a b t : ℝ) :
    ∀ᶠ u in 𝓝 t, (h.roots a b u).card ≤ (h.live a b t).card + 2*(h.idle a b t).card := by
  choose! A hA hx hc using (fun x (hx : x ∈ h.roots a b t) => h.local_cap hx)
  have he := h.cover (a:=a) (b:=b) (t:=t)
    (isOpen_biUnion (s:=↑(h.roots a b t)) (fun x e => hA x e))
    (fun x e => Set.mem_iUnion₂.mpr ⟨x,e,hx x e⟩)
  filter_upwards [he,(eventually_all_finset _).mpr hc] with u hu hc'
  let S := h.roots a b u
  let T := h.roots a b t
  let f := fun x => S.filter (· ∈ A x)
  have hf : S ⊆ T.biUnion f := by
    intro r hr
    obtain ⟨x,hx,hxr⟩ := Set.mem_iUnion₂.mp (hu r hr)
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hr,hxr⟩⟩
  refine (card_le_card hf).trans (card_biUnion_le.trans ((sum_le_sum hc').trans ?_))
  rw [← sum_filter_add_sum_filter_not T (fun x => Good Q a b x t)]
  have h1 : (∑ x ∈ h.live a b t, if Good Q a b x t then 1 else 2) = (h.live a b t).card := by
    convert sum_congr (s₁:=h.live a b t) (s₂:=h.live a b t) rfl
      (f:=fun x => if Good Q a b x t then 1 else 2) (g:=fun _ => (1:ℕ))
      (fun x hx => ite_eq_left (h.mem_live.mp hx).2) using 1
    simp
  have h2 : (∑ x ∈ h.idle a b t, if Good Q a b x t then 1 else 2) = 2*(h.idle a b t).card := by
    convert sum_congr (s₁:=h.idle a b t) (s₂:=h.idle a b t) rfl
      (f:=fun x => if Good Q a b x t then 1 else 2) (g:=fun _ => (2:ℕ))
      (fun x hx => ite_eq_right (h.mem_idle.mp hx).2) using 1
    simp [mul_comm]
  exact le_of_eq (congrArg₂ (· + ·) h1 h2)
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma cross_near {f : ℝ → ℝ} (ha : HasDerivAt f a x)
    (hz : f x = 0) (hne : a ≠ 0) : ∀ᶠ d in 𝓝[>] (0:ℝ), f (x-d)*f (x+d) < 0 := by
  have ht : Tendsto (fun d : ℝ => -d) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)) (a:=0))).neg,?_⟩
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact neg_ne_zero.mpr (ne_of_gt hd)
  have hu : Tendsto (fun d : ℝ => d) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℝ)) := by
    exact tendsto_id.mono_left (nhdsWithin_mono _ (fun _ hd => ne_of_gt hd))
  have h := ha.tendsto_slope_zero
  filter_upwards [((h.comp ht).mul (h.comp hu)).eventually_const_lt
    (mul_self_pos.mpr hne), self_mem_nhdsWithin] with d hd hd'
  simp only [Function.comp_apply,hz,sub_zero,smul_eq_mul,inv_neg,← sub_eq_add_neg] at hd
  have hd0 : 0 < d := hd'
  field_simp at hd
  linarith

lemma sign_ivt {f : ℝ → ℝ} (hf : Continuous f) (hab : a ≤ b)
    (he : f a * f b < 0) : ∃ x ∈ Set.Ioo a b, f x = 0 := by
  rcases mul_neg_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact intermediate_value_Ioo' hab hf.continuousOn ⟨h2,h1⟩
  · exact intermediate_value_Ioo hab hf.continuousOn ⟨h1,h2⟩
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma separated (S : Finset ℝ) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, x < y → x+d < y-d := by
  refine (eventually_all_finset S).mpr fun x _ => (eventually_all_finset S).mpr fun y _ => ?_
  by_cases h : x < y
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < (y-x)/2 by linarith))] with d hd _
    change d < (y-x)/2 at hd
    linarith
  exact Eventually.of_forall fun _ e => (h e).elim

lemma more {S T : Finset ℝ} (hr : ∀ x ∈ S, ∀ y ∈ S, x < y → x+ε < y-ε)
    (hp : ∀ x ∈ S, ∃ r ∈ T, r ∈ Set.Ioo (x-ε) (x+ε)) : S.card ≤ T.card := by
  choose! f hf hg using hp
  refine card_le_card_of_injOn f hf ?_
  intro x hx y hy hxy
  have hx' := hg x hx
  have hy' := hg y hy
  rcases lt_trichotomy x y with h|h|h
  · linarith [hx'.2,hy'.1,hr x hx y hy h]
  · exact h
  · linarith [hx'.1,hy'.2,hr y hy x hx h]

namespace Regular
variable (h : Regular P Q F m M)

lemma nearby (hx : x ∈ h.live a b t) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ u in 𝓝 t, ∃ r ∈ h.live a b u, r ∈ Set.Ioo (x-d) (x+d) := by
  obtain ⟨hz,hg⟩ := h.mem_live.mp hx
  obtain ⟨ε,he,he'⟩ := small_open (x:=x) (t:=t) (h.good_open (a:=a) (b:=b)) hg
  filter_upwards [cross_near (h.first x t) hz hg.2.2.2,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds he)] with d hd hd0 hd'
  change 0 < d at hd0
  change d < ε at hd'
  have hc (r : ℝ) : Continuous (fun u => P r u) :=
    h.ct.comp (continuous_const.prodMk continuous_id)
  filter_upwards [((hc (x-d)).mul (hc (x+d))).continuousAt.eventually
    (gt_mem_nhds hd), he'] with u hu hu'
  obtain ⟨r,hr,hz'⟩ := sign_ivt (f:=fun r => P r u)
    (h.ct.comp (continuous_id.prodMk continuous_const)) (by linarith : x-d ≤ x+d) hu
  exact ⟨r,h.mem_live.mpr ⟨hz',hu' r ⟨by linarith [hr.1],by linarith [hr.2]⟩⟩,hr⟩

lemma lower (a b t : ℝ) :
    ∀ᶠ u in 𝓝 t, (h.live a b t).card ≤ (h.live a b u).card := by
  obtain ⟨d,hr,hp⟩ := ((separated (h.live a b t)).and
    ((eventually_all_finset _).mpr fun _ hx => h.nearby hx)).exists
  filter_upwards [(eventually_all_finset _).mpr hp] with u hu
  exact more hr hu

end Regular
end LogJets
end

-- Sweep a triangular region. Counts can decrease only at critical or boundary points.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma sweep (f : ℝ → ℕ) (hab : a ≤ b) (h : ∀ t ∈ Set.Icc a b, ∀ᶠ u in 𝓝 t,
    (u < t → f u ≤ f t) ∧ (t < u → f t ≤ f u)) : f a ≤ f b := by
  let S := {t : ℝ | t ∈ Set.Icc a b ∧ f a ≤ f t}
  have ha : a ∈ S := ⟨⟨le_rfl,hab⟩,le_rfl⟩
  have hb : b ∈ upperBounds S := fun _ hu => hu.1.2
  have hn : S.Nonempty := ⟨a,ha⟩
  have hu : BddAbove S := ⟨b,hb⟩
  let t := sSup S
  have hat : a ≤ t := le_csSup hu ha
  have htb : t ≤ b := csSup_le hn hb
  obtain ⟨ε,he,he'⟩ := Metric.eventually_nhds_iff.mp (h t ⟨hat,htb⟩)
  have hg : f a ≤ f t := by
    obtain ⟨u,hs,ht⟩ := exists_lt_of_lt_csSup hn (show t-ε < sSup S by change t-ε<t;linarith)
    have hut : u ≤ t := le_csSup hu hs
    rcases hut.eq_or_lt with e|e
    · exact e ▸ hs.2
    · exact hs.2.trans ((he' (y:=u) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)).1 e)
  rcases htb.eq_or_lt with e|e
  · exact e ▸ hg
  obtain ⟨u,ht,hb⟩ := exists_between (lt_min e (show t < t+ε by linarith))
  obtain ⟨hb,hd⟩ := lt_min_iff.mp hb
  have hf := (he' (y:=u) (by rw [Real.dist_eq,abs_lt];constructor <;> linarith)).2 ht
  exact (not_lt_of_ge (le_csSup hu (show u ∈ S from ⟨⟨hat.trans ht.le,hb.le⟩,hg.trans hf⟩)) ht).elim
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma Regular.slab (h : Regular P Q F m M) (a b : ℝ) (E : Finset (ℝ × ℝ))
    (he : ∀ t ∈ Set.Icc b (b+3), ∀ x ∈ h.idle a b t, (x,t) ∈ E) :
    (h.roots a b b).card ≤ 2*E.card := by
  let C := fun t => E.filter (fun z => z.2 ≤ t)
  have hc : Monotone C := by
    intro s t hst x hx
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,h.trans hst⟩
  have hx : ∀ t ∈ Set.Icc b (b+3), (h.idle a b t).card ≤ (C t).card :=
    fun t ht => card_le_card_of_injOn (fun x => (x,t))
      (fun x e => mem_filter.mpr ⟨he t ht x e,le_rfl⟩) (fun _ _ _ _ e => congrArg Prod.fst e)
  let f := fun t => (h.live a b t).card + 2*(C t).card
  have hf : f b ≤ f (b+3) := by
    apply sweep f (by linarith)
    intro t ht
    filter_upwards [h.upper a b t,h.lower a b t] with u h1 h2
    constructor
    · intro hut
      have h3 : (h.idle a b t).card ≤ ((C t) \ (C u)).card := by
        refine card_le_card_of_injOn (fun x => (x,t)) (fun x e => ?_)
          (fun _ _ _ _ e => congrArg Prod.fst e)
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨he t ht x e,le_rfl⟩,
          fun e' => hut.not_ge (mem_filter.mp e').2⟩
      have h4 := card_sdiff_add_card_eq_card (hc hut.le)
      have h5 := h.live_add_idle a b u
      unfold f
      omega
    · intro htu
      exact Nat.add_le_add h2 (Nat.mul_le_mul_left _ (card_le_card (hc htu.le)))
  have hn : h.live a b (b+3) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x e
    obtain ⟨_,_,h2,h3,_⟩ := h.mem_live.mp e
    linarith
  have hs := hx b ⟨le_rfl,by linarith⟩
  have ht := h.live_add_idle a b b
  have hc' : (C (b+3)).card ≤ E.card := card_filter_le _ _
  unfold f at hf
  rw [hn,card_empty] at hf
  omega
end LogJets
end

-- Each exceptional point is charged at most nine times across all translated regions.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma box3 {x : ℝ} {k : ℤ} (h1 : (k:ℝ) ≤ x) (h2 : x ≤ (k:ℝ)+2) :
    k ∈ Icc (⌊x⌋-2) ⌊x⌋ := by
  have e := Int.floor_le x
  have hh : ⌊x⌋ ≤ k+2 := by exact_mod_cast e.trans h2
  exact mem_Icc.mpr ⟨by omega,Int.le_floor.mpr h1⟩

lemma box3' {x : ℝ} {k : ℤ} (h1 : x ≤ (k:ℝ)) (h2 : (k:ℝ) ≤ x+2) :
    k ∈ Icc ⌈x⌉ (⌈x⌉+2) := by
  have e := Int.le_ceil x
  have hh : k ≤ ⌈x⌉+2 := by exact_mod_cast h2.trans (add_le_add_left e _)
  exact mem_Icc.mpr ⟨Int.ceil_le.mpr h1,hh⟩

def nearBox (w : ℤ × ℤ) (z : ℝ × ℝ) :=
  (w.1:ℝ) ≤ z.1 ∧ z.1 ≤ (w.1:ℝ)+2 ∧ z.2-z.1 ≤ (w.2:ℝ) ∧ (w.2:ℝ) ≤ z.2-z.1+2

lemma nine (J : Finset (ℤ × ℤ)) (z : ℝ × ℝ) :
    (J.filter (fun w => nearBox w z)).card ≤ 9 := by
  have h : (J.filter (fun w => nearBox w z)) ⊆
      Icc (⌊z.1⌋-2) ⌊z.1⌋ ×ˢ Icc ⌈z.2-z.1⌉ (⌈z.2-z.1⌉+2) := by
    intro w hw
    obtain ⟨_,h1,h2,h3,h4⟩ := mem_filter.mp hw
    exact mem_product.mpr ⟨box3 h1 h2,box3' h3 h4⟩
  refine (card_le_card h).trans ?_
  rw [card_product,Int.card_Icc,Int.card_Icc]
  ring_nf
  decide

lemma box_sum (J : Finset (ℤ × ℤ)) (E : Finset (ℝ × ℝ)) :
    (∑ w ∈ J, (E.filter (nearBox w)).card) ≤ 9*E.card := by
  have e : ∀ {α : Type} (T : Finset α) (g : α → Prop), (T.filter g).card = ∑ x ∈ T, if g x then 1 else 0 := by
    intro α T g
    rw [← sum_filter];simp
  simp_rw [e]
  rw [sum_comm]
  have h := sum_le_sum (s:=E) (fun z _ => nine J z)
  simp_rw [e] at h
  simpa [mul_comm] using h
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma Cap.union {S T : Set (ℝ × ℝ)} (h : Cap S m) (g : Cap T n) : Cap (S ∪ T) (m+n) := by
  obtain ⟨U,hu,h⟩ := h
  obtain ⟨V,hv,g⟩ := g
  refine ⟨U ∪ V,(card_union_le _ _).trans (Nat.add_le_add hu hv),?_⟩
  exact fun z e => mem_union.mpr (e.imp (h z) (g z))

lemma Cap.bi {ι : Type} (J : Finset ι) {A : ι → Set (ℝ × ℝ)}
    (h : ∀ i, Cap (A i) m) : Cap {z | ∃ i ∈ J, z ∈ A i} (J.card*m) := by
  choose S hs he using h
  refine ⟨J.biUnion S, card_biUnion_le.trans ?_,?_⟩
  · simpa using sum_le_sum (s:=J) (fun i _ => hs i)
  · rintro z ⟨i,hi,hz⟩
    exact mem_biUnion.mpr ⟨i,hi,he i z hz⟩

def budget (m M K R : ℕ) := (16*M-1)*(16*m) + K*(16*m+16*m) + R*(16*M)

lemma Regular.events (h : Regular P Q F m M) (K R : Finset ℤ) :
    ∃ E : Finset (ℝ × ℝ), E.card ≤ budget m M K.card R.card ∧
      ∀ w ∈ K ×ˢ R, ∀ t : ℝ, (w.1:ℝ)+w.2 ≤ t →
      ∀ x ∈ h.idle w.1 (w.1+w.2) t, (x,t) ∈ E.filter (nearBox w) := by
  have h1 := h.critical
  have h2 := Cap.bi K (fun k => (h.vertical k).union (h.vertical (k+2)))
  have h3 := Cap.bi R (fun r => h.slant r)
  obtain ⟨E,he,hE⟩ := (h1.union h2).union h3
  refine ⟨E,he,?_⟩
  intro w hw t ht x hx
  obtain ⟨hk,hr⟩ := mem_product.mp hw
  obtain ⟨⟨e,l,u,s⟩,hg⟩ := h.mem_idle.mp hx
  refine mem_filter.mpr ⟨hE _ ?_,l,u,by change t-x ≤ _;linarith,by change _ ≤ t-x+2;linarith⟩
  by_cases hq : Q x t = 0
  · exact Or.inl (Or.inl ⟨e,hq⟩)
  rcases l.eq_or_lt with hl|hl
  · exact Or.inl (Or.inr ⟨_,hk,Or.inl ⟨e,hl.symm⟩⟩)
  rcases u.eq_or_lt with hu|hu
  · exact Or.inl (Or.inr ⟨_,hk,Or.inr ⟨e,hu⟩⟩)
  have hs := s.eq_or_lt.resolve_right (fun g => hg ⟨hl,hu,g,hq⟩)
  exact Or.inr ⟨_,hr,e,by change t=x+_;linarith⟩
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ}

lemma Regular.count (h : Regular P Q F m M) (K R : Finset ℤ) :
    Cap {z : ℝ × ℝ | P z.1 z.2 = 0 ∧ ∃ k ∈ K, ∃ r ∈ R, (k:ℝ) ≤ z.1 ∧
      z.1 ≤ (k:ℝ)+2 ∧ z.2 = (k:ℝ)+r} (18*budget m M K.card R.card) := by
  obtain ⟨E,he,hE⟩ := h.events K R
  let J := K ×ˢ R
  let S := fun w : ℤ × ℤ => (h.roots w.1 (w.1+w.2) (w.1+w.2)).image
    (fun x => (x,(w.1:ℝ)+w.2))
  have hS : ∀ w ∈ J, (S w).card ≤ 2*(E.filter (nearBox w)).card :=
    fun w hw => card_image_le.trans
      (h.slab w.1 (w.1+w.2) _ (fun t ht => hE w hw t ht.1))
  refine ⟨J.biUnion S,card_biUnion_le.trans ((sum_le_sum hS).trans ?_),?_⟩
  · rw [← Finset.mul_sum]
    have := box_sum J E
    omega
  rintro ⟨x,t⟩ ⟨e,k,hk,r,hr,l,u,s⟩
  change t = (k:ℝ)+r at s
  subst t
  refine mem_biUnion.mpr ⟨(k,r),mem_product.mpr ⟨hk,hr⟩,mem_image.mpr ⟨x,h.mem_roots.mpr
    ⟨e,l,u,?_⟩,rfl⟩⟩
  change (k:ℝ)+r ≤ x-k+(k+r)
  change (k:ℝ) ≤ x at l
  linarith

lemma Regular.narrow (h : Regular P Q F m M) (K R : ℕ) :
    Cap {z : ℝ × ℝ | P z.1 z.2 = 0 ∧ 0 ≤ z.1 ∧ z.1 ≤ K ∧ |z.2-z.1| ≤ R ∧
      ∃ l : ℤ, z.2 = l} (18*budget m M (K+1) (2*R+3)) := by
  apply (h.count (Icc 0 K) (Icc (-(R:ℤ)-1) (R+1))).mono
  · rintro ⟨x,t⟩ ⟨e,hx,hx',ht,l,hl⟩
    change t = (l:ℝ) at hl
    change 0 ≤ x at hx
    change x ≤ (K:ℝ) at hx'
    change |t-x| ≤ (R:ℝ) at ht
    subst t
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    have h3 := abs_le.mp ht
    refine ⟨e,⌊x⌋,mem_Icc.mpr ⟨Int.floor_nonneg.mpr hx,by exact_mod_cast h1.trans hx'⟩,
      l-⌊x⌋,mem_Icc.mpr ⟨?_,?_⟩,h1,by change x ≤ _;linarith,?_⟩
    · exact_mod_cast (show -(R:ℝ)-1 ≤ (l:ℝ)-⌊x⌋ by linarith [h3.1])
    · exact_mod_cast (show (l:ℝ)-⌊x⌋ ≤ (R:ℝ)+1 by linarith [h3.2])
    · simp
  · rw [Int.card_Icc,Int.card_Icc]
    have e : ((R:ℤ)+1+1-(-(R:ℤ)-1)).toNat = 2*R+3 := by omega
    simp [e]
end LogJets
end

-- A rational approximation gives short edges parallel to a family of horizontal lines.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ}

def α : ℝ := Real.log 2 / Real.log 3

lemma α_pos : 0 < α := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

lemma α_lt : α < 1 := (div_lt_one (Real.log_pos (by norm_num : (1:ℝ)<3))).mpr
  (Real.log_lt_log (by norm_num) (by norm_num))

def δ (p q : ℕ) := q*α-p

lemma δ_eq (p q : ℕ) :
    δ p q * Real.log 3 = q*Real.log 2 - p*Real.log 3 := by
  have := Real.log_pos (show (1:ℝ)<3 by norm_num)
  unfold δ α
  field_simp

lemma δ_ne (p : ℕ) (hq : 0 < q) : δ p q ≠ 0 := by
  intro e
  have h := δ_eq p q
  rw [e,zero_mul,eq_comm,sub_eq_zero,← Real.log_pow,← Real.log_pow] at h
  have he : (2:ℝ)^q = 3^p := Real.log_injOn_pos (by simp only [Set.mem_Ioi];positivity) (by simp only [Set.mem_Ioi];positivity) h
  have hh : 2^q = 3^p := by exact_mod_cast he
  have hd : 2 ∣ 3^p := hh ▸ dvd_pow_self 2 hq.ne'
  exact (show ¬(2:ℕ) ∣ 3 by decide) (Nat.prime_two.dvd_of_dvd_pow hd)

structure Approx (p q N : ℕ) : Prop where
  small : p ≤ q
  large : q ≤ N
  pos : 0 < q
  coprime : Nat.Coprime p q
  close : |δ p q| * N ≤ 1

lemma approx (hn : 0 < N) : ∃ p q, Approx p q N := by
  obtain ⟨v,hv,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  have hp : 0 < (v.den:ℝ) := by exact_mod_cast v.den_pos
  have h1 : |(v.den:ℝ)*α-v.num| * (N+1:ℝ) ≤ 1 := by
    have e : (v.den:ℝ)*α-v.num = (α-(v:ℝ))*v.den := by
      rw [Rat.cast_def]
      field_simp
    rw [e,abs_mul,abs_of_pos hp,mul_right_comm,mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp hv
  have h2 := mul_le_mul_of_nonneg_left (show (1:ℝ)<N+1 by simp [hn]).le
    (abs_nonneg ((v.den:ℝ)*α-v.num))
  have h3 := abs_le.mp (show |(v.den:ℝ)*α-v.num| ≤ 1 by linarith)
  have hn0 : 0 ≤ (v.num:ℝ) := by
    have h4 := mul_pos hp α_pos
    have h5 : (-1:ℤ) < v.num := by exact_mod_cast (show (-1:ℝ)<v.num by linarith [h3.2])
    exact_mod_cast (show (0:ℤ) ≤ v.num by omega)
  have h4 : (v.num:ℝ) ≤ v.den := by
    have h5 := mul_lt_mul_of_pos_left α_lt hp
    have h6 : v.num < (v.den:ℤ)+1 := by exact_mod_cast (show (v.num:ℝ)<v.den+1 by linarith [h3.1])
    exact_mod_cast (show v.num ≤ (v.den:ℤ) by omega)
  have hn' : (v.num.natAbs:ℝ) = v.num := by rw [Nat.cast_natAbs,Int.cast_abs,abs_of_nonneg hn0]
  refine ⟨v.num.natAbs,v.den,?_,hd,v.den_pos,v.reduced,?_⟩
  · exact_mod_cast hn'.trans_le h4
  · unfold δ
    rw [hn']
    nlinarith [abs_nonneg ((v.den:ℝ)*α-v.num)]
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ}

def W (a b : ℝ) (z : ℕ × ℕ) := a^z.1*b^z.2
def X (q : ℕ) (z : ℕ × ℕ) := (q:ℝ)*(α*z.1+z.2)
def Y (p q : ℕ) (z : ℕ × ℕ) := p*(z.1:ℝ)+q*(z.2:ℝ)
def box (d : ℕ) := range (2*d+1) ×ˢ range (2*d+1)

lemma mem_box {z : ℕ × ℕ} : z ∈ box d ↔ z.1 ≤ 2*d ∧ z.2 ≤ 2*d := by
  simp [box]

lemma xy (z : ℕ × ℕ) : X q z = Y p q z + δ p q * z.1 := by
  unfold X Y δ
  ring

structure Flip (a b : ℝ) (p q : ℕ) : Prop where
  a1 : |a|=1
  b1 : |b|=1
  rev : a^q = -b^p

lemma Approx.flip (h : Approx p q N) : ∃ a b, Flip a b p q := by
  by_cases hq : Odd q
  · exact ⟨-1,1,by simp,by simp,by simp [hq.neg_one_pow]⟩
  have hp : Odd p := by
    by_contra e
    have hd := Nat.dvd_gcd (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp e))
      (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hq))
    rw [h.coprime.gcd_eq_one] at hd
    exact (by decide : ¬(2:ℕ) ∣ 1) hd
  exact ⟨1,-1,by simp,by simp,by simp [hp.neg_one_pow]⟩

lemma Flip.switch (h : Flip a b p q) (i j : ℕ) (hj : p ≤ j) :
    W a b (i+q,j-p) = -W a b (i,j) := by
  simp only [W,pow_add,h.rev]
  have e : b^p*b^(j-p) = b^j := by rw [← pow_add,Nat.add_sub_of_le hj]
  rw [← e]
  ring

lemma Flip.sign (h : Flip a b p q) (i j : ℕ) (hj : p ≤ j)
    (he : 0 < W a b (i,j) * x) (hf : 0 < W a b (i+q,j-p) * y) : x*y < 0 := by
  rw [h.switch i j hj] at hf
  have h1 := mul_pos he hf
  by_contra! e
  nlinarith [mul_nonneg (sq_nonneg (W a b (i,j))) e]
end LogJets
end

-- One zero per edge. Coprimality makes their open interiors disjoint on each line.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ}

def base (d : ℕ) (z : ℕ × ℕ) := (z.1,d+z.2)
def level (d p q : ℕ) (z : ℕ × ℕ) := Y p q (base d z)
def slide (d p q : ℕ) (z : ℕ × ℕ) (t : ℝ) := level d p q z + δ p q * t

lemma shift (i j : ℕ) (hj : p ≤ j) : Y p q (i+q,j-p) = Y p q (i,j) := by
  simp only [Y,Nat.cast_add,Nat.cast_sub hj]
  ring

lemma edge (hr : Regular P Q F m M) (ha : Approx p q N) (hf : Flip a b p q)
    (hn : N ≤ d) (h : ∀ z ∈ box d, 0 < W a b z * P (X q z) (Y p q z))
    {z : ℕ × ℕ} (hz : z ∈ range d ×ˢ range d) :
    ∃ t ∈ Set.Ioo (z.1:ℝ) (z.1+q), P (slide d p q z t) (level d p q z) = 0 := by
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  rw [mem_range] at hi hj
  have hq := ha.large
  have hp := ha.small
  have hb : p ≤ d+z.2 := by omega
  let f := fun t => P (slide d p q z t) (level d p q z)
  have hc : Continuous f :=
    hr.ct.comp (show Continuous (fun t => (slide d p q z t,level d p q z)) by unfold slide;fun_prop)
  refine sign_ivt hc (by simp) ?_
  have hs := hf.sign z.1 (d+z.2) hb (h (base d z) (mem_box.mpr
    (by simp only [base];constructor <;> omega)))
    (h (z.1+q,d+z.2-p) (mem_box.mpr (by constructor <;> dsimp <;> omega)))
  rw [xy (p:=p) (base d z),xy (p:=p) (z.1+q,d+z.2-p),shift _ _ hb] at hs
  simp only [Nat.cast_add,base] at hs
  exact hs

lemma slide_range (ha : Approx p q N) (hn : N ≤ d) {z : ℕ × ℕ}
    (hz : z ∈ range d ×ˢ range d) (ht : t ∈ Set.Ioo (z.1:ℝ) (z.1+q)) :
    0 ≤ slide d p q z t ∧ slide d p q z t ≤ (4*d*N : ℕ) := by
  have hi : (z.1:ℝ) < d := by exact_mod_cast mem_range.mp (mem_product.mp hz).1
  have hj : (z.2:ℝ) < d := by exact_mod_cast mem_range.mp (mem_product.mp hz).2
  have hq : (q:ℝ) ≤ N := by exact_mod_cast ha.large
  have hp : (p:ℝ) ≤ q := by exact_mod_cast ha.small
  have hd : (N:ℝ) ≤ d := by exact_mod_cast hn
  have ht0 := (Nat.cast_nonneg _).trans ht.1.le
  simp only [slide,level,Y,base,δ]
  push_cast
  constructor
  · nlinarith [mul_nonneg (Nat.cast_nonneg p (α:=ℝ)) (Nat.cast_nonneg z.1),
      mul_nonneg (Nat.cast_nonneg q (α:=ℝ)) (Nat.cast_nonneg z.2),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg q) α_pos.le) ht0,
      mul_le_mul_of_nonneg_left (show t-z.1 ≤ (d:ℝ) by linarith [ht.2]) (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg d)]
  · nlinarith [mul_le_mul_of_nonneg_left ht.1.le (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_left (show α*t ≤ 2*d by nlinarith [ht.2,α_lt]) (Nat.cast_nonneg q),
      mul_le_mul_of_nonneg_left hj.le (Nat.cast_nonneg q),
      mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg d)]
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ}

lemma approx_gap (ha : Approx p q N)
    (he : p*i+q*j=p*k+q*l) (h : i ≤ k) (hk : k < i+q) : i=k := by
  have hd : q ∣ p*(k-i) := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right q l)).mpr
    rw [Nat.mul_sub]
    have : p*i ≤ p*k := Nat.mul_le_mul_left _ h
    rw [show p*k-p*i+q*l=q*j by omega]
    exact dvd_mul_right q j
  have hh := ha.coprime.symm.dvd_of_dvd_mul_left hd
  by_contra e
  have := Nat.le_of_dvd (show 0 < k-i by omega) hh
  omega

lemma no_overlap (ha : Approx p q N) {z w : ℕ × ℕ}
    (ht : t ∈ Set.Ioo (z.1:ℝ) (z.1+q)) (hu : x ∈ Set.Ioo (w.1:ℝ) (w.1+q))
    (e : (slide d p q z t,level d p q z) = (slide d p q w x,level d p q w)) : z=w := by
  obtain ⟨e1,e2⟩ := Prod.mk.inj e
  rw [slide,slide,e2] at e1
  have he := mul_left_cancel₀ (δ_ne p ha.pos) (add_left_cancel e1)
  unfold level Y base at e2
  have hn : p*z.1+q*(d+z.2) = p*w.1+q*(d+w.2) := by exact_mod_cast e2
  have hk : w.1 < z.1+q := by
    exact_mod_cast (show (w.1:ℝ) < z.1+q by linarith [hu.1,ht.2])
  have hl : z.1 < w.1+q := by
    exact_mod_cast (show (z.1:ℝ) < w.1+q by linarith [hu.2,ht.1])
  have h1 : z.1 = w.1 := (le_total z.1 w.1).elim
    (fun e => approx_gap ha hn e hk) (fun e => (approx_gap ha hn.symm e hl).symm)
  rw [h1] at hn
  exact Prod.ext h1 (Nat.add_left_cancel (Nat.mul_left_cancel ha.pos (Nat.add_left_cancel hn)))

lemma slide_close (ha : Approx p q N) (hn : N ≤ d) (hr : 2*d ≤ R*N) {z : ℕ × ℕ}
    (hz : z ∈ range d ×ˢ range d) (ht : t ∈ Set.Ioo (z.1:ℝ) (z.1+q)) :
    |level d p q z - slide d p q z t| ≤ (R:ℝ) := by
  have hi : (z.1:ℝ) < d := by exact_mod_cast mem_range.mp (mem_product.mp hz).1
  have hq : (q:ℝ) ≤ d := by exact_mod_cast ha.large.trans hn
  have hr' : 2*(d:ℝ) ≤ R*N := by exact_mod_cast hr
  have ht0 := (Nat.cast_nonneg _).trans ht.1.le
  have hp : (0:ℝ) < N := by exact_mod_cast ha.pos.trans_le ha.large
  rw [slide,← sub_sub,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg ht0]
  apply le_of_mul_le_mul_right _ hp
  nlinarith [ht.2,mul_le_mul_of_nonneg_right ha.close ht0]
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ}

lemma reg_cost (hr : Regular P Q F m M) (ha : Approx p q N) (hf : Flip a b p q)
    (hn : N ≤ d) (hc : 2*d ≤ R*N) (h : ∀ z ∈ box d, 0 < W a b z * P (X q z) (Y p q z)) :
    d*d ≤ 18*budget m M (4*d*N+1) (2*R+3) := by
  let S := range d ×ˢ range d
  choose! f ht he using (fun z (hz : z ∈ S) => edge hr ha hf hn h hz)
  obtain ⟨U,hu,hU⟩ := hr.narrow (4*d*N) R
  have hs : S.card ≤ U.card := by
    refine card_le_card_of_injOn (fun z => (slide d p q z (f z),level d p q z))
      (fun z hz => ?_) (fun z hz w hw e => no_overlap ha (ht z hz) (ht w hw) e)
    have hx := slide_range ha hn hz (ht z hz)
    exact hU _ ⟨he z hz,hx.1,hx.2,slide_close ha hn hc hz (ht z hz),
      (p:ℤ)*z.1+(q:ℤ)*(d+z.2),by simp [level,Y,base]⟩
  simpa [S] using hs.trans hu

structure Scale (d N m M : ℕ) : Prop where
  pos : 0 < N
  bound : N ≤ d
  sm : 0 < m
  order : 2*m ≤ M
  low : 100000*m*N ≤ d
  high : 100000*M ≤ d*N

lemma Scale.budget_small (h : Scale d N m M) (hr : R*N ≤ 3*d) :
    18*budget m M (4*d*N+1) (2*R+3) < d*d := by
  have h1 : 100000*m*M ≤ d*d := by
    apply Nat.le_of_mul_le_mul_right _ h.pos
    nlinarith [Nat.mul_le_mul_right M h.low,Nat.mul_le_mul_left d h.high]
  have h2 : 100000*m*d*N ≤ d*d := by nlinarith [Nat.mul_le_mul_left d h.low]
  have h3 : 100000*m ≤ d*d := by
    have hd := h.pos.trans_le h.bound
    have hh := Nat.le_mul_of_pos_right (100000*m) h.pos
    exact (hh.trans h.low).trans (Nat.le_mul_of_pos_right _ hd)
  have h4 : 100000*M*R ≤ 3*d*d := by
    nlinarith [Nat.mul_le_mul_right R h.high,Nat.mul_le_mul_left d hr]
  have h5 : 100000*M ≤ d*d := h.high.trans (Nat.mul_le_mul_left d h.bound)
  have h6 : 0 < d*d := Nat.mul_pos (h.pos.trans_le h.bound) (h.pos.trans_le h.bound)
  unfold budget
  have h7 := Nat.mul_le_mul_right (16*m) (Nat.sub_le (16*M) 1)
  nlinarith
end LogJets
end

-- Separate the origin from the convex hull of signed moment vectors to obtain a forbidden polynomial.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ}

lemma no_sign (hs : Scale d N m M) (ha : Approx p q N) (hf : Flip a b p q)
    (hp : Low m M (4*m*M) P) (h : ∀ z ∈ box d, 0 < W a b z * P (X q z) (Y p q z)) :
    False := by
  obtain ⟨_,_,_,hr,h⟩ := perturb _ _ _ _ hp hs.sm hs.order h
  let R := 2*d/N+1
  have hc : 2*d ≤ R*N := by
    have e := Nat.mod_add_div (2*d) N
    have f := Nat.mod_lt (2*d) hs.pos
    unfold R
    nlinarith
  have hl : R*N ≤ 3*d := by
    unfold R
    nlinarith [Nat.div_mul_le_self (2*d) N,hs.bound]
  exact (hs.budget_small hl).not_ge (reg_cost hr ha hf hs.bound hc h)

abbrev Pt := ℕ × ℕ
def L (z : Pt) := z.1 * Real.log 2 + z.2 * Real.log 3

def vec (m M : ℕ) (a b : ℝ) (z : Pt) (i : Fin M × Fin m) :=
  W a b z * (L z)^i.1.val * (z.1:ℝ)^i.2.val

def linL (q : ℕ) (x _ : ℝ) := Real.log 3/q*x
def linA (p q : ℕ) (x y : ℝ) := (δ p q)⁻¹ * (x-y)

lemma linL_eq (ha : Approx p q N) (z : Pt) : linL q (X q z) (Y p q z) = L z := by
  have := ha.pos
  have := Real.log_pos (show (1:ℝ)<3 by norm_num)
  unfold linL X α L
  field_simp

lemma linA_eq (ha : Approx p q N) (z : Pt) : linA p q (X q z) (Y p q z) = z.1 := by
  rw [linA,xy (p:=p),add_sub_cancel_left,inv_mul_cancel_left₀ (δ_ne _ ha.pos)]

def poly (p q : ℕ) (c : Fin M × Fin m → ℝ) (x y : ℝ) :=
  ∑ i, c i * ((linL q x y)^i.1.val * (linA p q x y)^i.2.val)

lemma poly_low (hs : Scale d N m M) (p q : ℕ) (c : Fin M × Fin m → ℝ) :
    Low m M (4*m*M) (poly p q c) := by
  have h1 : Low m M m (linL q) := lowX.scale _
  have h2 : Low m M M (linA p q) :=
    ((lowX.mono (by have := hs.order;omega : m ≤ M)).sub lowY).scale _
  unfold poly
  refine Low.sum _ _ (fun i _ => (((h1.pow i.1.val).mul (h2.pow i.2.val)).scale _).mono ?_)
  nlinarith [Nat.mul_le_mul_left m i.1.isLt.le,Nat.mul_le_mul_left M i.2.isLt.le]
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ}

lemma lin_repr {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → ℝ) →L[ℝ] ℝ) (x : ι → ℝ) :
    f x = ∑ i, x i * f (Pi.single i (1:ℝ)) := by
  have he : (∑ i, x i • (Pi.single i (1:ℝ) : ι → ℝ)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = f (∑ i, x i • (Pi.single i (1:ℝ) : ι → ℝ)) := congrArg f he.symm
    _ = _ := by rw [map_sum];simp

lemma hull (hs : Scale d N m M) (ha : Approx p q N) (hf : Flip a b p q) :
    0 ∈ convexHull ℝ ((vec m M a b) '' (box d : Set Pt)) := by
  by_contra h
  obtain ⟨f,u,hu,hf'⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    ((((box d).finite_toSet.image _).isCompact_convexHull ℝ).isClosed) h
  rw [map_zero] at hu
  let c := fun i => f (Pi.single i (1:ℝ))
  apply no_sign hs ha hf (poly_low hs p q c)
  intro z hz
  have he := hu.trans (hf' _ (subset_convexHull ℝ _ (Set.mem_image_of_mem _ hz)))
  rw [lin_repr] at he
  convert he using 1
  unfold poly
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [linL_eq ha,linA_eq ha]
  unfold vec c
  ring

structure Jets (d m M : ℕ) where
  a : ℝ
  b : ℝ
  a1 : |a| = 1
  b1 : |b| = 1
  ι : Type
  S : Finset ι
  f : ι → Pt
  w : ι → ℝ
  mem : ∀ i ∈ S, f i ∈ box d
  nonneg : ∀ i ∈ S, 0 ≤ w i
  mass : (∑ i ∈ S, w i) = 1
  moment : ∀ k < M, ∀ l < m, (∑ i ∈ S,
    w i * W a b (f i) * L (f i)^k * ((f i).1:ℝ)^l) = 0

lemma jets (hs : Scale d N m M) : Nonempty (Jets d m M) := by
  obtain ⟨p,q,ha⟩ := approx hs.pos
  obtain ⟨a,b,hf⟩ := ha.flip
  obtain ⟨ι,inst,w,z,h1,h2,h3,h4⟩ := mem_convexHull_iff_exists_fintype.mp (hull hs ha hf)
  choose f hm he using h3
  refine ⟨a,b,hf.a1,hf.b1,ι,univ,f,w,fun i _ => hm i,fun i _ => h1 i,h2,?_⟩
  intro k hk l hl
  have hh := congrFun h4 (⟨k,hk⟩,⟨l,hl⟩)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
  rw [← hh]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← he i]
  simp only [vec]
  ring
end LogJets
end

-- Truncate the exponential separately in the logarithmic and transverse coordinates.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def truncE (n : ℕ) (z : ℂ) := ∑ k ∈ range n, z^k / (k.factorial:ℂ)

lemma trunc_le (n : ℕ) (z : ℂ) : ‖truncE n z‖ ≤ Real.exp ‖z‖ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  exact Real.sum_le_exp_of_nonneg (norm_nonneg _) _

lemma half (hu : 0 ≤ u) : Real.exp (-1-u) ≤ 1/2 := by
  have h1 := Real.add_one_le_exp 1
  calc
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := by rw [Real.exp_neg,← one_div];gcongr;linarith

lemma tail (hu : 0 ≤ u) (hr : 10*r ≤ n*u)
    (hz : ‖z‖ ≤ n * Real.exp (-1-u)) :
    ‖Complex.exp z - truncE n z‖ ≤ 2*Real.exp (-10*r) := by
  have h0 : ‖z‖ / (n.succ:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    refine hz.trans ((mul_le_mul_of_nonneg_left (half hu) (Nat.cast_nonneg n)).trans ?_)
    push_cast
    linarith
  refine (Complex.exp_bound' h0).trans ?_
  rw [mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ((n:ℝ)*Real.exp (-1-u))^n / n.factorial := by gcongr
    _ = (n:ℝ)^n / n.factorial * Real.exp (-1-u)^n := by rw [mul_pow,div_mul_eq_mul_div]
    _ ≤ Real.exp n * Real.exp (-1-u)^n :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp n (Nat.cast_nonneg _) _)
        (by positivity)
    _ ≤ _ := by rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp];nlinarith
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

structure Orders (m M : ℕ) (H κ r : ℝ) : Prop where
  one : 1 ≤ H
  gain : H ≤ r
  pos : 0 < κ
  main : 2*H ≤ M*Real.exp (-1-Real.log H/4)
  aux : 2*H*Real.exp (-κ*H) ≤ m*Real.exp (-1-κ*H/2)
  long : 10*r ≤ M*(Real.log H/4)
  short : 10*r ≤ m*(κ*H/2)

lemma Orders.small (ho : Orders m M H κ r) : Real.exp (-κ*H) ≤ 1 := by
  have h := ho.pos
  have h' := ho.one
  rw [Real.exp_le_one_iff]
  nlinarith

lemma prod_tail (ho : Orders m M H κ r)
    (ha : ‖A‖ ≤ 2*H) (hb : ‖B‖ ≤ 2*H*Real.exp (-κ*H)) :
    ‖Complex.exp A * Complex.exp B - truncE M A * truncE m B‖ ≤
      4*Real.exp (2*H-10*r) := by
  have hH : 0 < H := by linarith [ho.one]
  have ta := tail (by have := Real.log_nonneg ho.one;positivity) ho.long (ha.trans ho.main)
  have tb := tail (by have := ho.pos;positivity) ho.short (hb.trans ho.aux)
  have hc : ‖truncE M A‖ ≤ Real.exp (2*H) :=
    (trunc_le _ _).trans (Real.exp_le_exp.mpr ha)
  have hd : ‖Complex.exp B‖ ≤ Real.exp (2*H) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hb.trans
      (mul_le_of_le_one_right (by positivity) ho.small)))
  rw [show Complex.exp A * Complex.exp B - truncE M A * truncE m B =
    (Complex.exp A-truncE M A) * Complex.exp B + truncE M A * (Complex.exp B-truncE m B)
    by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul ta hd (norm_nonneg _) (by positivity))
    (mul_le_mul hc tb (norm_nonneg _) (by positivity))).trans ?_
  rw [sub_eq_add_neg,← neg_mul,Real.exp_add]
  exact le_of_eq (by ring)
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

namespace Jets
variable (D : Jets d m M)

def Sgn (D : Jets d m M) (i : D.ι) := (W D.a D.b (D.f i) : ℂ)

lemma sgn_norm (i : D.ι) : ‖D.Sgn i‖ = 1 := by
  simp [Sgn,W,Complex.norm_real,Real.norm_eq_abs,D.a1,D.b1]

lemma mixed (A B : ℂ) (hk : k < M) (hl : l < m) :
    (∑ i ∈ D.S, (D.w i:ℂ) * D.Sgn i * ((A*L (D.f i))^k/k.factorial) *
      ((B*(D.f i).1)^l/l.factorial)) = 0 := by
  have hh := congrArg (fun t : ℝ => (t:ℂ)) (D.moment k hk l hl)
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_zero] at hh
  calc
    _ = (∑ i ∈ D.S, (D.w i:ℂ) * D.Sgn i * (L (D.f i):ℂ)^k * ((D.f i).1:ℂ)^l) *
        (A^k/k.factorial * (B^l/l.factorial)) := by
      rw [Finset.sum_mul]
      refine sum_congr rfl (fun i _ => ?_)
      rw [mul_pow,mul_pow]
      ring
    _ = 0 := by unfold Sgn; rw [hh,zero_mul]

lemma vanish (A B : ℂ) :
    (∑ i ∈ D.S, (D.w i:ℂ) * D.Sgn i *
      (truncE M (A*L (D.f i)) * truncE m (B*(D.f i).1))) = 0 := by
  simp only [truncE,← mul_assoc,Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  refine sum_eq_zero (fun k hk => ?_)
  rw [sum_comm]
  exact sum_eq_zero (fun l hl => D.mixed A B (mem_range.mp hl) (mem_range.mp hk))

end Jets
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

lemma avg_norm {ι : Type} {S : Finset ι} {w : ι → ℝ} {f : ι → ℂ}
    (hn : ∀ i ∈ S, 0 ≤ w i) (hm : (∑ i ∈ S, w i) = 1)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ r) : ‖∑ i ∈ S, (w i:ℂ) * f i‖ ≤ r := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ S, w i * r := by
      refine sum_le_sum (fun i hi => ?_)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn i hi)]
      exact mul_le_mul_of_nonneg_left (hf i hi) (hn i hi)
    _ = _ := by rw [← Finset.sum_mul,hm,one_mul]

lemma L_nn (z : Pt) : 0 ≤ L z := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))

lemma L_box {z : Pt} (hz : z ∈ box d) : L z ≤ 6*d := by
  have h1 : (z.1:ℝ) ≤ 2*d := by exact_mod_cast (mem_box.mp hz).1
  have h2 : (z.2:ℝ) ≤ 2*d := by exact_mod_cast (mem_box.mp hz).2
  unfold L
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

lemma Jets.descent (D : Jets d m M) (ho : Orders m M H κ r)
    (hd : 8*(d:ℝ) ≤ H) (ha : ‖A‖ ≤ 2) (hb : ‖B‖ ≤ Real.exp (-κ*H)) :
    ‖∑ i ∈ D.S, (D.w i:ℂ) * (D.Sgn i *
      (Complex.exp (A*L (D.f i)) * Complex.exp (B*(D.f i).1)))‖ ≤
      4*Real.exp (2*H-10*r) := by
  conv_lhs =>
    arg 1
    rw [← sub_zero (∑ i ∈ D.S, _),← D.vanish A B,← sum_sub_distrib]
  simp only [mul_assoc,← mul_sub]
  refine avg_norm D.nonneg D.mass (fun i hi => ?_)
  rw [norm_mul,D.sgn_norm,one_mul]
  apply prod_tail ho
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (L_nn _)]
    exact (mul_le_mul_of_nonneg_right ha (L_nn _)).trans
      (by linarith [L_box (D.mem i hi),Nat.cast_nonneg d (α:=ℝ)])
  · rw [norm_mul,Complex.norm_natCast,mul_comm]
    have h1 : ((D.f i).1:ℝ) ≤ 2*d := by exact_mod_cast (mem_box.mp (D.mem i hi)).1
    exact mul_le_mul (by linarith [Nat.cast_nonneg d (α:=ℝ)]) hb
      (norm_nonneg _) (by linarith [ho.one])
end LogJets
end

-- Use a rotation with a quantitative lower bound for nonzero steps.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def wave (t : ℝ) := Complex.exp ((t:ℂ)*(2*Real.pi*Complex.I))

lemma wave_add (u v : ℝ) : wave (u+v) = wave u * wave v := by
  rw [wave,wave,wave,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_int (k : ℤ) : wave k = 1 := by
  rw [wave,Complex.ofReal_intCast,Complex.exp_int_mul_two_pi_mul_I]

lemma wave_eq {x y : ℝ} {k : ℤ} (e : x = y+k) : wave x = wave y := by
  rw [e,wave_add,wave_int,mul_one]

lemma phase (ha : |a|=1) (hz : ‖z‖=1) :
    ∃ t ∈ Set.Ico (0:ℝ) 1, z = (a:ℂ)*wave (-t) := by
  let w := z/(a:ℂ)
  let u := -w.arg / (2*Real.pi)
  have h : ‖w‖ = 1 := by simp [w,hz,Complex.norm_real,Real.norm_eq_abs,ha]
  have e := Complex.norm_mul_exp_arg_mul_I w
  rw [h,Complex.ofReal_one,one_mul] at e
  refine ⟨Int.fract u,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_⟩
  have he : wave (-Int.fract u) = wave (-u) :=
    wave_eq (k:=⌊u⌋) (by linarith [Int.fract_add_floor u])
  have hu : -u*(2*Real.pi) = w.arg := by
    unfold u
    have := Real.pi_pos
    field_simp
  have hu' : ((-u:ℝ):ℂ)*(2*Real.pi*Complex.I) = w.arg*Complex.I := by
    rw [← mul_assoc]
    congr 1
    exact_mod_cast hu
  rw [he,wave,hu',e]
  have h0 : (a:ℂ) ≠ 0 := by
    have : a ≠ 0 := by intro h; simp [h] at ha
    exact_mod_cast this
  rw [show w=z/(a:ℂ) from rfl,mul_div_cancel₀ _ h0]

def Lower (C : ℝ) := ∀ {p q N : ℕ}, 2 ≤ N → Approx p q N →
  1 ≤ 2 * (N:ℝ)^C * |δ p q|
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

lemma step_pos (x : ℝ) (hy : 0 < y) :
    ∃ n : ℕ, ∃ k : ℤ, (n:ℝ)*y ≤ 1 ∧ |x+n*y-k| ≤ y := by
  let u := (⌈x⌉-x)/y
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Int.le_ceil _)) hy.le
  have h1 := (le_div_iff₀ hy).mp (Nat.floor_le hu)
  have h2 := (div_lt_iff₀ hy).mp (Nat.lt_floor_add_one u)
  refine ⟨⌊u⌋₊,⌈x⌉,by linarith [Int.ceil_lt_add_one x],abs_le.mpr ?_⟩
  constructor <;> linarith

lemma step (x : ℝ) (hy : y ≠ 0) :
    ∃ n : ℕ, ∃ k : ℤ, (n:ℝ)*|y| ≤ 1 ∧ |x+n*y-k| ≤ |y| := by
  rcases hy.lt_or_gt with h|h
  · obtain ⟨n,k,hn,hk⟩ := step_pos (-x) (neg_pos.mpr h)
    rw [abs_of_neg h]
    refine ⟨n,-k,hn,?_⟩
    rw [Int.cast_neg,show x+n*y- -k = -(-x+n*(-y)-k) by ring,abs_neg]
    exact hk
  rw [abs_of_pos h]
  exact step_pos x h

lemma aligned {C : ℝ} (hc : Lower C) (hn : 2 ≤ N) (x y : ℝ) :
    ∃ l : ℕ, ∃ k : ℤ, (l:ℝ) ≤ 2*(N:ℝ)^C*N ∧ |(y+l)*α-x-k| * N ≤ 1 := by
  obtain ⟨p,q,ha⟩ := approx (show 0 < N by omega)
  obtain ⟨n,k,hn',hk⟩ := step (y*α-x) (δ_ne p ha.pos)
  have h1 := le_of_mul_le_mul_right (hn'.trans (hc hn ha)) (abs_pos.mpr (δ_ne _ ha.pos))
  refine ⟨n*q,k+(n:ℤ)*p,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul h1 (by exact_mod_cast ha.large) (Nat.cast_nonneg _) (by positivity)
  · push_cast
    rw [show (y+n*q)*α-x-(k+n*p) = y*α-x+n*δ p q-k by unfold δ;ring]
    exact (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)).trans ha.close
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

lemma align_size {C : ℝ} (hc : 0 < C) (hk : 2*κ*(C+1)=1) (hh : 10 ≤ κ*H) :
    ∃ Q : ℕ, 2 ≤ Q ∧ 8 * Real.exp (κ*H) ≤ Q ∧ (Q:ℝ)^C*Q ≤ Real.exp H := by
  let Q := ⌊Real.exp (2*κ*H)⌋₊
  have h1 := Nat.lt_floor_add_one (Real.exp (2*κ*H))
  have h2 := Real.add_one_le_exp (κ*H)
  have e : Real.exp (2*κ*H) = Real.exp (κ*H) * Real.exp (κ*H) := by
    rw [← Real.exp_add];congr 1;ring
  have h3 : 8 * Real.exp (κ*H) ≤ Q := by
    change Real.exp (2*κ*H) < (Q:ℝ)+1 at h1
    rw [e] at h1
    nlinarith
  have hQ : 2 ≤ Q := by exact_mod_cast (show (2:ℝ) ≤ Q by linarith)
  refine ⟨Q,hQ,h3,?_⟩
  rw [← Real.rpow_add_one (by exact_mod_cast (show Q ≠ 0 by omega) : (Q:ℝ) ≠ 0)]
  calc
    _ ≤ Real.exp (2*κ*H) ^ (C+1) := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.floor_le (by positivity)) (by positivity)
    _ = _ := by rw [← Real.exp_mul];congr 1;nlinarith [congrArg (fun t => t*H) hk]

lemma align_scaled {C : ℝ} (hl : Lower C) (hc : 0 < C) (hk : 2*κ*(C+1)=1)
    (hh : 10 ≤ κ*H) (x y : ℝ) :
    ∃ l : ℕ, ∃ k : ℤ, (l:ℝ) ≤ 2 * Real.exp H ∧
      |(y+l)*α-x-k| * (2*Real.pi) ≤ Real.exp (-κ*H) := by
  obtain ⟨Q,hq,he,hf⟩ := align_size hc hk hh
  obtain ⟨l,k,hu,hv⟩ := aligned hl hq x y
  refine ⟨l,k,by linarith,?_⟩
  rw [neg_mul,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),mul_assoc]
  have hπ := mul_le_mul_of_nonneg_right (show 2*Real.pi ≤ 8 by linarith [Real.pi_lt_four])
    (Real.exp_pos (κ*H)).le
  exact (mul_le_mul_of_nonneg_left (hπ.trans he) (abs_nonneg _)).trans hv
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def tm (u : ℝ) := u * (2*Real.pi) / Real.log 3
def err (u : ℝ) := ((u*(2*Real.pi):ℝ):ℂ)*Complex.I

lemma tm_bound (hn : 10 ≤ N) (h0 : 0 ≤ y) (hy : y ≤ 1+2*N) :
    0 ≤ tm y ∧ tm y+1 ≤ (N:ℝ)^3 := by
  have hp := Real.log_pos (show (1:ℝ)<3 by norm_num)
  have hl : (1:ℝ)/2 < Real.log 3 := by
    linarith [Real.log_two_gt_d9,Real.log_lt_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)<3)]
  have ht : tm y ≤ 16*y := by
    rw [tm,div_le_iff₀ hp]
    nlinarith [Real.pi_lt_four]
  have hN : (10:ℝ) ≤ N := by exact_mod_cast hn
  refine ⟨by unfold tm;positivity,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right (show (100:ℝ) ≤ (N:ℝ)^2 by nlinarith)
    (Nat.cast_nonneg N)]

lemma err_norm (x : ℝ) : ‖err x‖ = |x| * (2*Real.pi) := by
  rw [err,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (show 0 < 2*Real.pi by positivity)]

lemma tm_id (x y : ℝ) (k : ℤ) :
    wave (-x) = Complex.exp (err (y*α-x-k)-Complex.I*tm y*Real.log 2) := by
  have hp := Real.log_pos (show (1:ℝ)<3 by norm_num)
  have h : (y*α-x-k)*(2*Real.pi)-tm y*Real.log 2 = (-x-k)*(2*Real.pi) := by
    unfold α tm
    field_simp
    ring
  have hh := congrArg (fun t : ℝ => (t:ℂ)) h
  simp only [Complex.ofReal_sub,Complex.ofReal_mul] at hh
  rw [show wave (-x) = wave (-x-k) from wave_eq (k:=k) (by ring),wave,err]
  rw [mul_comm Complex.I, mul_right_comm (tm y:ℂ) Complex.I]
  rw [← sub_mul]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul]
  rw [hh]
  push_cast
  congr 1
  ring

lemma tm_id' (y : ℝ) (n : ℕ) :
    wave (-y) = Complex.exp (-Complex.I*tm (y+n)*Real.log 3) := by
  have hp := Real.log_pos (show (1:ℝ)<3 by norm_num)
  rw [show wave (-y) = wave (-(y+n)) from wave_eq (k:=n) (by push_cast;ring),wave]
  have h : tm (y+n) * Real.log 3 = (y+n)*(2*Real.pi) := by unfold tm;field_simp
  rw [mul_assoc (-Complex.I),← Complex.ofReal_mul,h]
  push_cast
  congr 1
  ring
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def waveTerm (s z w : ℂ) (e : Pt) :=
  z^e.1 * w^e.2 * Complex.exp (s*L e)

def slot (x : ℝ) (j : ℕ) := (x:ℂ)+Complex.I*j

def red (s : ℂ) (t : ℝ) := s - Complex.I*t

lemma red_slot (ht : 0 ≤ t) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ‖red (slot x ⌈t⌉₊) t‖ ≤ 2 := by
  rw [red,slot,show (x:ℂ)+Complex.I*⌈t⌉₊-Complex.I*t =
    (x:ℂ)+Complex.I*((⌈t⌉₊-t:ℝ):ℂ) by push_cast;ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hx.1,
    abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil _))]
  linarith [hx.2,Nat.ceil_lt_add_one ht]

lemma waveTerm_eq (s : ℂ) (e : Pt)
    (hz : z = (a:ℂ) * Complex.exp (B-Complex.I*t*Real.log 2))
    (hw : w = (b:ℂ) * Complex.exp (-Complex.I*t*Real.log 3)) :
    waveTerm s z w e = (W a b e : ℂ) *
      (Complex.exp (red s t * L e) * Complex.exp (B*e.1)) := by
  rw [waveTerm,hz,hw,W,mul_pow,mul_pow,← Complex.exp_nat_mul,← Complex.exp_nat_mul]
  push_cast
  rw [show ∀ A B C D E : ℂ, A*B*(C*D)*E=A*C*(B*D*E) by intros;ring]
  rw [← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  unfold red L
  push_cast
  congr 2
  ring

lemma align {C : ℝ} (hl : Lower C) (hc : 0 < C) (hk : 2*κ*(C+1)=1)
    (hn : 10 ≤ N) (hh : 10 ≤ κ*Real.log N)
    (ha : |a|=1) (hb : |b|=1) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ∃ t : ℝ, ∃ B : ℂ, 0 ≤ t ∧ ⌈t⌉₊ ≤ N^3 ∧ ‖B‖ ≤ Real.exp (-κ*Real.log N) ∧
      z = (a:ℂ) * Complex.exp (B-Complex.I*t*Real.log 2) ∧
      w = (b:ℂ) * Complex.exp (-Complex.I*t*Real.log 3) := by
  obtain ⟨x,_,ex⟩ := phase ha hz
  obtain ⟨y,hy,ey⟩ := phase hb hw
  obtain ⟨l,k,hl',he⟩ := align_scaled hl hc hk hh x y
  rw [Real.exp_log (by exact_mod_cast (show 0 < N by omega))] at hl'
  obtain ⟨ht,ht'⟩ := tm_bound (y:=y+l) hn (by linarith [hy.1,Nat.cast_nonneg l (α:=ℝ)])
    (by linarith [hy.2])
  refine ⟨tm (y+l),err ((y+l)*α-x-k),ht,?_,by rwa [err_norm],?_,?_⟩
  · exact_mod_cast ((Nat.ceil_lt_add_one ht).le.trans ht')
  · rwa [← tm_id]
  · rwa [← tm_id']
end LogJets
end

-- Round the aligned time up. The remaining bounded displacement is absorbed by the long expansion.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

lemma Jets.decay (D : Jets d m M) (ho : Orders m M (Real.log N) κ r)
    (hd : 8*(d:ℝ) ≤ Real.log N) {C : ℝ} (hl : Lower C) (hc : 0 < C)
    (hk : 2*κ*(C+1)=1) (hn : 10 ≤ N) (hh : 10 ≤ κ*Real.log N)
    (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ∃ j : ℕ, j ≤ N^3 ∧ ∀ x ∈ Set.Icc (0:ℝ) 1,
      ‖∑ i ∈ D.S, (D.w i:ℂ) * waveTerm (slot x j) z w (D.f i)‖ ≤
      4*Real.exp (2*Real.log N-10*r) := by
  obtain ⟨t,B,ht,hj,hB,hz',hw'⟩ := align hl hc hk hn hh D.a1 D.b1 hz hw
  refine ⟨⌈t⌉₊,hj,fun x hx => ?_⟩
  simp_rw [fun e => waveTerm_eq (slot x ⌈t⌉₊) e hz' hw']
  exact D.descent ho hd (red_slot ht hx) hB

def sample (N : ℕ) := (range (N+1) ×ˢ range (N+1)).filter
  (fun t => 2^t.1 * 3^t.2 ≤ N)

lemma log_num (u : Pt) : Real.log ((2:ℝ)^u.1*3^u.2) = L u := by
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,L]

lemma mem_sample (hn : 0 < N) {u : Pt} :
    u ∈ sample N ↔ L u ≤ Real.log N := by
  rw [← log_num,Real.log_le_log_iff (by positivity) (by positivity)]
  have he : (2:ℝ)^u.1*3^u.2 ≤ N ↔ 2^u.1*3^u.2 ≤ N := by norm_cast
  rw [he,sample,mem_filter,mem_product,mem_range,mem_range]
  refine and_iff_right_of_imp fun h => ?_
  constructor
  · have hh := Nat.lt_two_pow_self (n:=u.1)
    have h' : 2^u.1 ≤ N := (Nat.le_mul_of_pos_right _ (by positivity)).trans h
    omega
  · have hh := Nat.lt_two_pow_self (n:=u.2)
    have h' : 3^u.2 ≤ N := (Nat.le_mul_of_pos_left _ (by positivity)).trans h
    have : 2^u.2 ≤ 3^u.2 := by gcongr; norm_num
    omega
end LogJets
end

-- Cut away a thin strip before translating, preserving nearly the whole triangle.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def core (N d : ℕ) := (sample N).filter (fun z => 16*d ≤ z.1)
def cut (d : ℕ) (e : Pt) := (e.1-16*d,e.2)

lemma sample_lower (hn : 0 < N) : Real.log N ^ 2 ≤ 16 * ((sample N).card:ℝ) := by
  let k := ⌊Real.log N / 4⌋₊
  have hl := Real.log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast hn)
  have hk : (k:ℝ) ≤ Real.log N / 4 := Nat.floor_le (by positivity)
  have hs : range (k+1) ×ˢ range (k+1) ⊆ sample N := by
    intro z hz
    have h1 : (z.1:ℝ) ≤ k := by
      exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hz).1)
    have h2 : (z.2:ℝ) ≤ k := by
      exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hz).2)
    rw [mem_sample hn,L]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have h1 := card_le_card hs
  rw [card_product,card_range] at h1
  have h2 : ((k:ℝ)+1)*((k:ℝ)+1) ≤ (sample N).card := by exact_mod_cast h1
  have h3 : Real.log N / 4 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  nlinarith

lemma core_loss (hn : 0 < N) (hh : 1 ≤ Real.log N) :
    ((sample N).card:ℝ) ≤ (core N d).card + 48*d*Real.log N := by
  let S := (sample N).filter (fun z => ¬16*d ≤ z.1)
  let k := ⌊2*Real.log N⌋₊
  have hs : S ⊆ range (16*d) ×ˢ range (k+1) := by
    intro z hz
    obtain ⟨e,he⟩ := mem_filter.mp hz
    refine mem_product.mpr ⟨mem_range.mpr (lt_of_not_ge he),
      mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor ?_))⟩
    rw [mem_sample hn,L] at e
    have h0 := Real.log_two_gt_d9
    have h1 := Real.log_lt_log (show (0:ℝ)<2 by norm_num) (show (2:ℝ)<3 by norm_num)
    nlinarith
  have h1 := card_le_card hs
  rw [card_product,card_range,card_range] at h1
  have h2 : (S.card:ℝ) ≤ 16*d*((k:ℝ)+1) := by exact_mod_cast h1
  have h3 : (k:ℝ) ≤ 2 * Real.log N := Nat.floor_le (by linarith)
  have h4 : ((core N d).card:ℝ) + S.card = (sample N).card := by
    exact_mod_cast (show (core N d).card + S.card = (sample N).card from
      card_filter_add_card_filter_not ..)
  nlinarith [Nat.cast_nonneg d (α:=ℝ)]
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

lemma core_ratio (hn : 0 < N) (hh : 1 ≤ Real.log N) (he : 0 < ε)
    (hd : 1000*(1+ε)*d ≤ ε*Real.log N) :
    ((sample N).card:ℝ) ≤ (1+ε)*(core N d).card := by
  have h1 := mul_le_mul_of_nonneg_left (sample_lower hn) he.le
  have h2 := mul_le_mul_of_nonneg_right hd (show 0 ≤ Real.log N by linarith)
  have h3 := mul_le_mul_of_nonneg_left (core_loss (d:=d) hn hh) (show 0 ≤ 1+ε by positivity)
  nlinarith [mul_nonneg he.le (Nat.cast_nonneg (sample N).card (α:=ℝ))]

lemma sample_pos (hn : 0 < N) (hh : 1 ≤ Real.log N) : 0 < ((sample N).card:ℝ) := by
  nlinarith [sample_lower hn]

lemma core_pos (hn : 0 < N) (hh : 1 ≤ Real.log N) (he : 0 < ε)
    (hd : 1000*(1+ε)*d ≤ ε*Real.log N) : 0 < ((core N d).card:ℝ) :=
  pos_of_mul_pos_right ((sample_pos hn hh).trans_le (core_ratio hn hh he hd)) (by positivity)

lemma core_cut {e : Pt} (hn : 0 < N) (hc : e ∈ core N d) :
    L (cut d e) + 6*d ≤ Real.log N := by
  obtain ⟨e1,e2⟩ := mem_filter.mp hc
  rw [mem_sample hn,L] at e1
  simp only [L,cut,Nat.cast_sub e2]
  push_cast
  nlinarith [Real.log_two_gt_d9]

lemma cut_inj (N d : ℕ) : Set.InjOn (cut d) (core N d) := by
  intro z hz w hw he
  have h1 := (mem_filter.mp hz).2
  have h2 := (mem_filter.mp hw).2
  simp only [cut,Prod.mk.injEq] at he
  exact Prod.ext (by omega) he.2

lemma L_add (e f : Pt) : L (e+f) = L e + L f := by
  simp only [L,Prod.fst_add,Prod.snd_add,Nat.cast_add]
  ring

def moved (N d : ℕ) (f : Pt) := (core N d).image (fun e => cut d e + f)

lemma moved_sub (hn : 0 < N) {f : Pt} (hf : f ∈ box d) : moved N d f ⊆ sample N := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  rw [mem_sample hn,L_add]
  exact (add_le_add_right (L_box hf) _).trans (core_cut hn he)

lemma shift_inj (N d : ℕ) (f : Pt) :
    Set.InjOn (fun e => cut d e + f) (core N d) :=
  fun _ he _ he' h => cut_inj N d he he' (add_right_cancel h)
end LogJets
end

-- Convolve the finite measure with the uniform measure on the remaining shifted points.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

namespace Jets
variable (D : Jets d m M)

def lift (D : Jets d m M) (N : ℕ) (e : Pt) :=
  (∑ i ∈ D.S, if e ∈ moved N d (D.f i) then D.w i else 0) / ((core N d).card:ℝ)

lemma lift_nn (N : ℕ) (e : Pt) : 0 ≤ D.lift N e := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  refine sum_nonneg (fun i hi => ?_)
  split
  · exact D.nonneg i hi
  · exact le_rfl

lemma lift_le (N : ℕ) (e : Pt) : D.lift N e ≤ 1 / ((core N d).card:ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← D.mass]
  refine sum_le_sum (fun i hi => ?_)
  split
  · exact le_rfl
  · exact D.nonneg i hi

lemma lift_mass (hn : 0 < N) (hc : 0 < ((core N d).card:ℝ)) :
    (∑ e ∈ sample N, D.lift N e) = 1 := by
  unfold lift
  rw [← sum_div,sum_comm,div_eq_iff hc.ne',← D.mass,Finset.sum_mul]
  refine sum_congr rfl (fun i hi => ?_)
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (moved_sub hn (D.mem i hi)),
    moved,sum_const,card_image_of_injOn (shift_inj N d (D.f i))]
  simp [mul_comm]

end Jets

lemma wave_add_pt (s z w : ℂ) (e f : Pt) :
    waveTerm s z w (e+f) = waveTerm s z w e * waveTerm s z w f := by
  simp only [waveTerm,Prod.fst_add,Prod.snd_add,pow_add,L_add,Complex.ofReal_add,
    mul_add,Complex.exp_add]
  ring

lemma wave_norm {e : Pt} (hz : ‖z‖=1) (hw : ‖w‖=1)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hle : L e ≤ H) :
    ‖waveTerm (slot x j) z w e‖ ≤ Real.exp H := by
  simp [waveTerm,hz,hw,Complex.norm_exp,slot]
  exact (mul_le_of_le_one_left (L_nn _) hx.2).trans hle
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def eval (N : ℕ) (u : Pt → ℝ) (s z w : ℂ) :=
  ∑ e ∈ sample N, (u e:ℂ) * waveTerm s z w e

lemma mean_mass {ι : Type} {S : Finset ι} (hs : 0 < (S.card:ℝ)) :
    (∑ _i ∈ S, (1:ℝ) / S.card) = 1 := by
  simp only [sum_const,nsmul_eq_mul,one_div,mul_inv_cancel₀ hs.ne']

lemma Jets.lift_eval (D : Jets d m M) (hn : 0 < N) (s z w : ℂ) :
    eval N (D.lift N) s z w =
      (∑ i ∈ D.S, (D.w i:ℂ)*waveTerm s z w (D.f i)) *
      ∑ e ∈ core N d, Complex.ofReal ((1:ℝ) / (core N d).card) * waveTerm s z w (cut d e) := by
  simp only [eval,lift,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,
    apply_ite Complex.ofReal,Complex.ofReal_zero,sum_div,Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  simp only [ite_div,zero_div,ite_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (moved_sub hn (D.mem i hi)),moved,
    sum_image (shift_inj N d _), Finset.mul_sum]
  refine sum_congr rfl (fun e _ => ?_)
  rw [wave_add_pt,Complex.ofReal_one]
  ring

lemma Jets.lift_eval_norm (D : Jets d m M) (hn : 0 < N) (hc : 0 < ((core N d).card:ℝ))
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : ‖z‖=1) (hw : ‖w‖=1)
    (he : ‖∑ i ∈ D.S, (D.w i:ℂ) * waveTerm (slot x j) z w (D.f i)‖ ≤
      4*Real.exp (2*Real.log N-10*r)) :
    ‖eval N (D.lift N) (slot x j) z w‖ ≤ 4*Real.exp (3*Real.log N-10*r) := by
  rw [D.lift_eval hn,norm_mul,show 3*Real.log N-10*r=2*Real.log N-10*r+Real.log N by ring,
    Real.exp_add,← mul_assoc]
  refine mul_le_mul he ?_ (norm_nonneg _) (by positivity)
  exact avg_norm (S:=core N d) (w:=fun _ => (1:ℝ) / (core N d).card)
    (f:=fun e => waveTerm (slot x j) z w (cut d e)) (fun _ _ => by positivity) (mean_mass hc) (fun e hu =>
    wave_norm (H:=Real.log N) hz hw hx (by linarith [core_cut hn hu,Nat.cast_nonneg d (α:=ℝ)]))
end LogJets
end

-- An exponentially small uniform component makes every coefficient strictly positive.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def uniform (N : ℕ) (_ : Pt) := (1:ℝ)/(sample N).card
def mix (N : ℕ) (v : Pt → ℝ) (t : ℝ) (e : Pt) := (1-t)*v e + t*uniform N e

lemma mix_mass {v : Pt → ℝ} (hv : (∑ e ∈ sample N, v e) = 1)
    (hs : 0 < ((sample N).card:ℝ)) (t : ℝ) :
    (∑ e ∈ sample N, mix N v t e) = 1 := by
  simp only [mix,sum_add_distrib,← Finset.mul_sum,hv]
  have hh : ∑ e ∈ sample N, uniform N e = 1 := mean_mass hs
  rw [hh];ring

lemma mix_eval (N : ℕ) (v : Pt → ℝ) (t : ℝ) (s z w : ℂ) :
    eval N (mix N v t) s z w =
    ((1-t:ℝ):ℂ)*eval N v s z w + (t:ℂ)*eval N (uniform N) s z w := by
  simp only [mix,eval,Complex.ofReal_add,Complex.ofReal_mul,add_mul,
    sum_add_distrib,Finset.mul_sum,mul_assoc]

lemma Jets.mix_bounds (D : Jets d m M) (hn : 0 < N) (hh : 1 ≤ Real.log N)
    (he : 0 < ε) (hd : 1000*(1+ε)*d ≤ ε*Real.log N)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (e : Pt) :
    0 < mix N (D.lift N) t e ∧ mix N (D.lift N) t e ≤ (1+ε)/(sample N).card := by
  have hs := sample_pos hn hh
  have hc := core_pos hn hh he hd
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have h2 : 1 / ((core N d).card:ℝ) ≤ (1+ε)/(sample N).card := by
    rw [div_le_div_iff₀ hc hs,one_mul]
    exact core_ratio hn hh he hd
  have h3 : uniform N e ≤ (1+ε)/(sample N).card :=
    div_le_div_of_nonneg_right (by linarith) hs.le
  unfold mix
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg h1 (D.lift_nn _ _))
    (mul_pos h0 (div_pos zero_lt_one hs)),?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left ((D.lift_le N e).trans h2) h1)
    (mul_le_mul_of_nonneg_left h3 h0.le)).trans ?_
  exact le_of_eq (by ring)
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

lemma uniform_eval (hn : 0 < N) (hh : 1 ≤ Real.log N)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ‖eval N (uniform N) (slot x j) z w‖ ≤ Real.exp (Real.log N) := by
  refine avg_norm (w:=uniform N) (f:=waveTerm (slot x j) z w)
    (fun _ _ => by unfold uniform;positivity) (mean_mass (sample_pos hn hh)) ?_
  exact fun e he => wave_norm hz hw hx ((mem_sample hn).mp he)

lemma absorb (hh : 1 ≤ H) (hr : H ≤ r) :
    4*Real.exp (3*H-10*r) + Real.exp (-10*r)*Real.exp H ≤ Real.exp (-r) := by
  rw [← Real.exp_add]
  calc
    _ ≤ 4*Real.exp (3*H-10*r)+Real.exp (3*H-10*r) :=
      by exact add_le_add_right (Real.exp_le_exp.mpr (by linarith)) _
    _ = 5*Real.exp (3*H-10*r) := by ring
    _ ≤ Real.exp (9*r-3*H)*Real.exp (3*H-10*r) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (9*r-3*H)]) (by positivity)
    _ = _ := by rw [← Real.exp_add];congr 1;ring

lemma mix_norm {v : Pt → ℝ} (hn : 0 < N) (hh : 1 ≤ Real.log N) (hr : Real.log N ≤ r)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : ‖z‖=1) (hw : ‖w‖=1)
    (hv : ‖eval N v (slot x j) z w‖ ≤ 4*Real.exp (3*Real.log N-10*r)) :
    ‖eval N (mix N v (Real.exp (-10*r))) (slot x j) z w‖ ≤ Real.exp (-r) := by
  have ht := Real.exp_pos (-10*r)
  have he : Real.exp (-10*r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [mix_eval]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr he),abs_of_pos ht]
  exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hv)
    (mul_le_mul_of_nonneg_left (uniform_eval hn hh hx hz hw) ht.le)).trans (absorb hh hr)
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ}

def Goal (N : ℕ) (ε r : ℝ) :=
  ∃ u : Pt → ℝ, (∑ e ∈ sample N, u e) = 1 ∧
    (∀ e ∈ sample N, 0 < u e ∧ u e ≤ (1+ε)/(sample N).card) ∧
    ∀ z w : ℂ, ‖z‖=1 → ‖w‖=1 → ∃ j : ℕ, j ≤ N^3 ∧
      ∀ x ∈ Set.Icc (0:ℝ) 1, ‖eval N u (slot x j) z w‖ ≤ Real.exp (-r)

lemma assemble {C : ℝ} (hl : Lower C) (hc : 0 < C) (hk : 2*κ*(C+1)=1)
    (he : 0 < ε) (hn : 10 ≤ N) (hh : 10 ≤ κ*Real.log N)
    (hs : Scale d n m M) (hd : 1000*(1+ε)*d ≤ ε*Real.log N)
    (hd' : 8*(d:ℝ) ≤ Real.log N) (ho : Orders m M (Real.log N) κ r) :
    Goal N ε r := by
  obtain ⟨D⟩ := jets hs
  have hn' : 0 < N := by omega
  have h1 := ho.one
  have h2 := ho.gain
  have hS := sample_pos hn' h1
  have hC := core_pos hn' h1 he hd
  have ht : Real.exp (-10*r) ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by linarith)⟩
  refine ⟨mix N (D.lift N) (Real.exp (-10*r)),mix_mass (D.lift_mass hn' hC) hS _,
    fun e _ => D.mix_bounds hn' h1 he hd ht e,?_⟩
  intro z w hz hw
  obtain ⟨j,hj,he⟩ := D.decay ho hd' hl hc hk hn hh hz hw
  exact ⟨j,hj,fun x hx => mix_norm hn' h1 h2 hx hz hw (D.lift_eval_norm hn' hC hx hz hw (he x hx))⟩
end LogJets
end

-- Choose U and V with UV equal to H and U equal to V times log H. Here H is log N.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ} {U V : ℝ}

structure Room (H θ U V : ℝ) : Prop where
  ht : 0 < θ
  tiny : θ ≤ 1
  hm : 1 ≤ H
  hy : 1 ≤ Real.log H
  hu : 0 < U
  hv : 100 ≤ V
  product : U*V = H
  link : V*Real.log H = U
  reserve : 100 ≤ θ^2*U
  generous : 100*Real.exp (Real.log H/4) ≤ θ*V

lemma room (ht : 0 < θ) (ht' : θ ≤ 1) (hm : 1 ≤ H)
    (hy : 1 ≤ Real.log H) (hθ : 1000000 ≤ θ^2*Real.log H) :
    ∃ U V, Room H θ U V := by
  let Y := Real.log H
  let V := Real.sqrt (H/Y)
  have hy0 : 0 < Y := lt_of_lt_of_le zero_lt_one hy
  have hh : 0 < H := lt_of_lt_of_le zero_lt_one hm
  have he : V^2*Y = H := by
    unfold V
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hy0.ne']
  have hq : 10000*Y ≤ θ^2*Real.exp (Y/2) := by
    have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Y/2 by positivity)
    exact (show 10000*Y ≤ θ^2*(1+Y/2+(Y/2)^2/2) by
      change 1000000 ≤ θ^2*Y at hθ
      nlinarith [mul_le_mul_of_nonneg_right hθ hy0.le,mul_nonneg (sq_nonneg θ) hy0.le]).trans
        (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
  have h2 : (100*Real.exp (Y/4))^2*Y ≤ (θ*V)^2*Y := by
    have e1 : Real.exp (Y/4)^2 = Real.exp (Y/2) := by
      rw [sq,← Real.exp_add];congr 1;ring
    have e2 : Real.exp (Y/2)*Real.exp (Y/2) = H := by
      rw [← Real.exp_add,add_halves,Real.exp_log hh]
    rw [mul_pow,e1,mul_pow,mul_assoc (θ^2),he,← e2]
    nlinarith [mul_le_mul_of_nonneg_right hq (Real.exp_pos (Y/2)).le]
  have h3 : 100*Real.exp (Y/4) ≤ θ*V :=
    le_of_sq_le_sq (le_of_mul_le_mul_right h2 hy0) (by unfold V;positivity)
  have h4 : 100 ≤ V := by
    have := Real.one_le_exp (show 0 ≤ Y/4 by positivity)
    have hv := Real.sqrt_nonneg (H/Y)
    change 0 ≤ V at hv
    nlinarith
  refine ⟨V*Y,V,ht,ht',hm,hy,mul_pos (by linarith) hy0,h4,by nlinarith,rfl,?_,h3⟩
  change 1000000 ≤ θ^2*Y at hθ
  nlinarith [mul_le_mul_of_nonneg_right hθ (show 0 ≤ V by linarith)]
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ} {U V : ℝ}

namespace Room
variable (h : Room H θ U V)
include h

lemma tv : 100 ≤ θ*V := le_trans (by
  have ht := Real.one_le_exp (show 0 ≤ Real.log H/4 by linarith [h.hy])
  linarith) h.generous

lemma ule : U ≤ H := by nlinarith [h.product,h.hv,h.hu]

lemma tu : 100 ≤ θ*U := by
  nlinarith [h.reserve,mul_le_mul_of_nonneg_right
    (pow_le_of_le_one h.ht.le h.tiny (by decide : 2 ≠ 0)) h.hu.le]

lemma th : 100 ≤ θ*H := h.tu.trans (mul_le_mul_of_nonneg_left h.ule h.ht.le)

lemma kh (hk : θ ≤ κ) : 10 ≤ κ*H := by
  have h0 := h.hm
  have h1 := h.th
  nlinarith

lemma kh2 (hk : θ ≤ κ) : 100 ≤ κ^2*H :=
  h.reserve.trans (mul_le_mul (by have := h.ht;gcongr) h.ule h.hu.le (sq_nonneg _))

lemma vle : V ≤ θ*H := by
  have h1 := h.tu
  have h2 := h.hv
  rw [← h.product]
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ V by linarith)]

lemma tvh : 100*U ≤ θ*H*V := by
  nlinarith [h.ule,mul_le_mul_of_nonneg_left h.tv (show 0 ≤ H by linarith [h.hm])]

lemma power : H^(3/2:ℝ) * Real.sqrt (Real.log H) = H*U := by
  have hp : 0 < H := by linarith [h.hm]
  have h0 : 0 ≤ Real.log H := by linarith [h.hy]
  have hu : Real.sqrt H * Real.sqrt (Real.log H) = U := by
    apply (sq_eq_sq₀ (by positivity) h.hu.le).mp
    rw [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt h0,← h.product,mul_assoc,show Real.log (U*V)=Real.log H by rw [h.product],h.link,sq]
  rw [show (3/2:ℝ)=(1/2:ℝ)+1 by norm_num, Real.rpow_add_one hp.ne',
    ← Real.sqrt_eq_rpow,mul_comm (Real.sqrt H),mul_assoc,hu]

end Room
end LogJets
end

-- Round down both Taylor orders, the edge parameter and the support size.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ} {U V : ℝ}

structure Sizes (H θ U V : ℝ) (d n m M : ℕ) : Prop where
  d1 : 500000*θ*H ≤ d
  d2 : (d:ℝ) ≤ 1000000*θ*H
  n1 : V ≤ 2*n
  n2 : (n:ℝ) ≤ V
  m1 : θ*U ≤ 2*m
  m2 : (m:ℝ) ≤ θ*U
  M1 : θ*H*V ≤ 2*M
  M2 : (M:ℝ) ≤ θ*H*V

lemma Room.sizes (h : Room H θ U V) : ∃ d n m M, Sizes H θ U V d n m M := by
  have hd : 2 ≤ 1000000*θ*H := by linarith [h.th]
  have hn : 2 ≤ V := by linarith [h.hv]
  have hm : 2 ≤ θ*U := by linarith [h.tu]
  have hM : 2 ≤ θ*H*V := by nlinarith [h.th,h.hv]
  have hf : ∀ x : ℝ, 2 ≤ x → x ≤ 2*⌊x⌋₊ ∧ (⌊x⌋₊:ℝ) ≤ x :=
    fun x hx => ⟨by linarith [Nat.lt_floor_add_one x],Nat.floor_le (by linarith)⟩
  exact ⟨_,_,_,_,by linarith [(hf _ hd).1],(hf _ hd).2,
    (hf _ hn).1,(hf _ hn).2,(hf _ hm).1,(hf _ hm).2,(hf _ hM).1,(hf _ hM).2⟩

lemma Sizes.scale (g : Sizes H θ U V d n m M) (h : Room H θ U V) :
    Scale d n m M := by
  have hn : (0:ℝ)<n := by linarith [h.hv,g.n1]
  have hm : (0:ℝ) < m := by linarith [h.tu,g.m1]
  have h0 := h.ht
  have h1 := h.hu
  have h2 := h.th
  refine ⟨by exact_mod_cast hn,?_,by exact_mod_cast hm,?_,?_,?_⟩
  · exact_mod_cast (show (n:ℝ) ≤ d by linarith [g.n2,h.vle,g.d1])
  · have hu : θ*U ≤ U := mul_le_of_le_one_left h1.le h.tiny
    exact_mod_cast (show 2*(m:ℝ) ≤ M by linarith [g.m2,g.M1,h.tvh])
  · have e : (m:ℝ)*n ≤ θ*U*V := mul_le_mul g.m2 g.n2 hn.le (by positivity)
    rw [mul_assoc,h.product] at e
    exact_mod_cast (show 100000*(m:ℝ)*n ≤ d by linarith [g.d1])
  · have hh : 0 < H := by linarith [h.hm]
    have hv : 0 < V := by linarith [h.hv]
    have e := mul_le_mul g.d1 g.n1 hv.le (Nat.cast_nonneg _)
    exact_mod_cast (show 100000*(M:ℝ) ≤ d*n by linarith [g.M2,mul_pos (mul_pos h0 hh) hv])
end LogJets
end

noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ} {U V : ℝ}

lemma Sizes.main (g : Sizes H θ U V d n m M) (h : Room H θ U V) :
    2*H ≤ M*Real.exp (-1-Real.log H/4) := by
  have hp : 0 < H := by linarith [h.hm]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (1+Real.log H/4))
  rw [mul_assoc (M:ℝ),← Real.exp_add,show -1-Real.log H/4+(1+Real.log H/4)=0 by ring,
    Real.exp_zero,mul_one,Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_right h.generous hp.le
  have h2 := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
    (show 0 ≤ H*Real.exp (Real.log H/4) by positivity)
  linarith [g.M1,mul_pos hp (Real.exp_pos (Real.log H/4))]

lemma Sizes.aux (g : Sizes H θ U V d n m M) (h : Room H θ U V) (hk : θ ≤ κ) :
    2*H*Real.exp (-κ*H) ≤ m*Real.exp (-1-κ*H/2) := by
  have hp : 0 < H := by linarith [h.hm]
  apply le_of_mul_le_mul_right _ (Real.exp_pos (1+κ*H))
  rw [mul_assoc (2*H),mul_assoc (m:ℝ),← Real.exp_add,← Real.exp_add,
    show -κ*H+(1+κ*H)=1 by ring,show -1-κ*H/2+(1+κ*H)=κ*H/2 by ring]
  have hm : 1 ≤ (m:ℝ) := by linarith [g.m1,h.tu]
  have h1 := mul_le_mul_of_nonneg_right (h.kh2 hk) hp.le
  have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ κ*H/2 by linarith [h.kh hk])
  refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le hm)
  linarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hp.le,h.kh hk]

lemma Sizes.orders (g : Sizes H θ U V d n m M) (h : Room H θ U V) (hk : θ ≤ κ) :
    Orders m M H κ (θ^2/100 * H*U) := by
  have hp : 0 < H := by linarith [h.hm]
  have ht := h.ht
  have hu := h.hu
  have hv := h.hv
  have hy := h.hy
  refine ⟨h.hm,?_,ht.trans_le hk,g.main h,g.aux h hk,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right h.reserve hp.le]
  · have hh := mul_le_mul_of_nonneg_right g.M1 (show 0 ≤ Real.log H by linarith)
    have he : θ*H*V*Real.log H=θ*H*U := by rw [mul_assoc (θ*H),h.link]
    rw [he] at hh
    linarith [mul_le_mul_of_nonneg_left h.tiny (show 0 ≤ θ*H*U by positivity),
      mul_pos (mul_pos ht hp) hu]
  · have hκ := ht.trans_le hk
    linarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ θ*H*U by positivity),
      mul_le_mul_of_nonneg_right g.m1 (show 0 ≤ κ*H by positivity),
      mul_pos (mul_pos (mul_pos ht hκ) hp) hu]
end LogJets
end

-- Make all scale requirements simultaneous beyond a single threshold.
noncomputable section
namespace LogJets
open Finset Filter
open scoped Real Topology Classical ComplexConjugate
variable {m M n N i j k l d T R : ℕ} {x y a b c t ε : ℝ} {P Q F G : ℝ → ℝ → ℝ} {p q : ℕ} {u v r κ θ H : ℝ} {z w A B : ℂ} {U V : ℝ}

lemma choose_params (he : 0 < ε) (hk : 0 < κ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ κ ∧ θ ≤ 1 ∧ 8000000*θ ≤ 1 ∧ 1000000000*(1+ε)*θ ≤ ε := by
  let t := min κ (min (1/8000000) (ε/(1000000000*(1+ε))))
  have h0 : 0 < t := by unfold t;positivity
  have h1 : t ≤ κ := min_le_left _ _
  have h2 : t ≤ 1/8000000 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : t ≤ ε/(1000000000*(1+ε)) := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨t,h0,h1,by linarith,by linarith,by linarith [(le_div_iff₀ (by positivity)).mp h3]⟩

lemma threshold (ht : 0 < θ) : ∃ N₀ : ℕ, 10 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    1 ≤ Real.log N ∧ 1 ≤ Real.log (Real.log N) ∧ 1000000 ≤ θ^2*Real.log (Real.log N) := by
  let K := max 1 (1000000/θ^2)
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp (Real.exp K))
  refine ⟨max 10 n,le_max_left _ _,fun N hN => ?_⟩
  have hh : Real.exp (Real.exp K) < N :=
    hn.trans_le (by exact_mod_cast (le_max_right 10 n).trans hN)
  have h1 : Real.exp K ≤ Real.log N :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans hh)).mpr hh.le
  have h2 : K ≤ Real.log (Real.log N) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h1)).mpr h1
  have h3 : 1 ≤ K := le_max_left _ _
  have h4 : 1000000/θ^2 ≤ K := le_max_right _ _
  exact ⟨(Real.one_le_exp (by linarith : 0 ≤ K)).trans h1,h3.trans h2,
    by linarith [(div_le_iff₀ (by positivity)).mp (h4.trans h2)]⟩

lemma finish {C : ℝ} (hc : 0 < C) (hl : Lower C) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      Goal N ε (c*(Real.log N)^(3/2:ℝ)*Real.sqrt (Real.log (Real.log N))) := by
  let κ := 1/(2*(C+1))
  have hk : 0 < κ := by unfold κ;positivity
  have hk' : 2*κ*(C+1)=1 := by unfold κ;field_simp
  obtain ⟨θ,ht,hkθ,ht1,ht2,ht3⟩ := choose_params he hk
  obtain ⟨N₀,hn,hN⟩ := threshold ht
  refine ⟨θ^2/100,by positivity,N₀,by omega,fun N h => ?_⟩
  obtain ⟨h1,h2,h3⟩ := hN N h
  obtain ⟨U,V,g⟩ := room ht ht1 h1 h2 h3
  obtain ⟨d,n,m,M,s⟩ := g.sizes
  rw [mul_assoc (θ^2/100),g.power,← mul_assoc]
  refine assemble hl hc hk' he (hn.trans h) (g.kh hkθ) (s.scale g) ?_ ?_ (s.orders g hkθ)
  · linarith [mul_le_mul_of_nonneg_right ht3 (show 0 ≤ Real.log N by linarith),
      mul_le_mul_of_nonneg_left s.d2 (show 0 ≤ 1+ε by positivity)]
  · linarith [mul_le_mul_of_nonneg_right ht2 (show 0 ≤ Real.log N by linarith),s.d2]
end LogJets
end

-- Apply the verified lower bound to the logarithms of two and three.
noncomputable section
namespace LogJets

lemma lower_exists : ∃ C > (0:ℝ), Lower C := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.Baker1966LinearFormsInLogarithms 2 (by decide)
    ![2,3] (by intro i;fin_cases i <;> decide)
  refine ⟨C,hC,?_⟩
  intro p q N hn ha
  let b : Fin 2 → ℤ := ![(q:ℤ),-(p:ℤ)]
  have he : (∑ i : Fin 2, (b i:ℝ) * Real.log (![2,3] i : ℕ)) = δ p q * Real.log 3 := by
    simp [b,Fin.sum_univ_two,δ_eq,sub_eq_add_neg]
  have hp := Real.log_pos (show (1:ℝ)<3 by norm_num)
  have hb : ∀ i, (b i).natAbs ≤ N := by
    intro i
    fin_cases i
    · simpa [b] using ha.large
    · simpa [b] using ha.small.trans ha.large
  have hh := h b (by rw [he];exact mul_ne_zero (δ_ne _ ha.pos) hp.ne') N hn hb
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [he,abs_mul,abs_of_pos hp,Real.rpow_neg hN.le,← one_div,ge_iff_le,
    div_le_iff₀ (Real.rpow_pos_of_pos hN _)] at hh
  have hl : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  nlinarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ |δ p q| * (N:ℝ)^C by positivity)]

end LogJets
end

theorem Conjectures.TriangleLogSaving.Uh05 : (open scoped Classical in
let S := fun N : ℕ => (Finset.range (N+1) ×ˢ Finset.range (N+1)).filter
 (fun t => 2^t.1 * 3^t.2 ≤ N)
let prob := fun (N : ℕ) (u : ℕ × ℕ → ℝ) => (∀ t ∈ S N, 0 ≤ u t) ∧
 (∑ t ∈ S N, u t) = 1
let R := fun (N : ℕ) (u : ℕ × ℕ → ℝ) (j : ℕ) (z w : ℂ) =>
 sSup ((fun x : ℝ => ‖∑ t ∈ S N, (u t : ℂ)*z^t.1*w^t.2 *
 Complex.exp (((x:ℂ)+Complex.I*j)*Real.log ((2:ℝ)^t.1*3^t.2))‖) '' Set.Icc 0 1)
∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let L := Real.log N
∃ u, prob N u ∧ (∀ t ∈ S N, 0 < u t ∧ u t ≤ (1+ε)/(S N).card) ∧
∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 → ∃ j : ℕ, j ≤ N^3 ∧ R N u j z w ≤ Real.exp (-c*L^(3/2:ℝ)*Real.sqrt (Real.log L))) := by
  dsimp only
  intro ε he
  obtain ⟨C,hc,hl⟩ := LogJets.lower_exists
  obtain ⟨c,hc,N₀,hN,h⟩ := LogJets.finish hc hl he
  refine ⟨c,hc,N₀,hN,fun N hn => ?_⟩
  obtain ⟨u,hm,hu,hz⟩ := h N hn
  refine ⟨u,⟨fun e he => (hu e he).1.le,hm⟩,hu,fun z w hz' hw => ?_⟩
  obtain ⟨j,hj,hx⟩ := hz z w hz' hw
  refine ⟨j,hj,?_⟩
  apply csSup_le
  · exact (Set.nonempty_Icc.mpr zero_le_one).image _
  rintro _ ⟨x,h,rfl⟩
  rw [show -c * Real.log N ^ (3/2:ℝ) * Real.sqrt (Real.log (Real.log N)) =
    -(c * Real.log N ^ (3/2:ℝ) * Real.sqrt (Real.log (Real.log N))) by ring]
  convert hx x h using 3
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [LogJets.log_num]
  unfold LogJets.waveTerm LogJets.slot
  ring
