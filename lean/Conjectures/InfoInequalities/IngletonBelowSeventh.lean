import Mathlib

/-!
# The normalized Ingleton violation of four random variables is at most 1/7

The library part (entropy of observations, the copy step, the packed linear
certificate checker and the passage to `Fin 4 → Fin k`) is adapted from the
verified module `Conjectures.InfoInequalities.IngletonUpperChang` of this
repository (Apache-2.0); namespaces are renamed so that both can be imported.

New here: the five-step copy program
  (e,f) = (b,d) | a c,   (g,h) = (a,d) | b c,   (i,j) = (a,f) | c e,
  k = c | b e h j,       l = c | a b f h,
whose linear program has optimum exactly 1/7, and an integral certificate
(57 elementary inequalities, 72 copy equalities) in `cert`.
-/

/- Entropy of an observation is computed on the sample space. A finer
partition is smaller in the order on setoids. No positivity assumption is
made about atoms of the probability law. -/
namespace SeventhInfo
open Finset
open scoped Classical
noncomputable section

structure Law (Ω : Type) [Fintype Ω] where
  wt : Ω → ℝ
  nn : ∀ x, 0 ≤ wt x
  total : ∑ x, wt x = 1

namespace Law
variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

def avg (P : Law Ω) (v : Ω → ℝ) := ∑ x, P.wt x * v x

def mass (P : Law Ω) (S : Setoid Ω) (x : Ω) :=
  ∑ y, if S x y then P.wt y else 0

def H (P : Law Ω) (S : Setoid Ω) := -P.avg (fun x => Real.log (P.mass S x))

theorem avg_congr (P : Law Ω) {f g : Ω → ℝ}
    (h : ∀ x, 0 < P.wt x → f x = g x) : P.avg f = P.avg g := by
  apply sum_congr rfl
  intro x _
  rcases (P.nn x).eq_or_lt with he|he
  · simp [← he]
  rw [h x he]

theorem avg_sub (P : Law Ω) (f g : Ω → ℝ) :
    P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [avg,mul_sub,sum_sub_distrib]

theorem avg_add (P : Law Ω) (f g : Ω → ℝ) :
    P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp only [avg,mul_add,sum_add_distrib]

theorem avg_le (P : Law Ω) {f g : Ω → ℝ}
    (h : ∀ x, 0 < P.wt x → f x ≤ g x) : P.avg f ≤ P.avg g := by
  apply sum_le_sum
  intro x _
  rcases (P.nn x).eq_or_lt with he|he
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h x he) he.le

theorem mass_nn (P : Law Ω) (S : Setoid Ω) (x : Ω) : 0 ≤ P.mass S x := by
  apply sum_nonneg
  intro y _
  split
  · exact P.nn y
  exact le_rfl

theorem mass_pos (P : Law Ω) (S : Setoid Ω) {x : Ω} (hx : 0 < P.wt x) :
    0 < P.mass S x := by
  apply lt_of_lt_of_le hx
  unfold mass
  convert single_le_sum (f := fun y => if S x y then P.wt y else 0)
    (fun y _ => by split; exact P.nn y; exact le_rfl) (mem_univ x) using 1
  simp

theorem mass_congr (P : Law Ω) {S : Setoid Ω} {x y : Ω} (h : S x y) :
    P.mass S x = P.mass S y := by
  apply sum_congr rfl
  intro z _
  have e : S x z ↔ S y z :=
    ⟨S.iseqv.trans (S.iseqv.symm h), S.iseqv.trans h⟩
  simp only [e]

theorem H_top (P : Law Ω) : P.H ⊤ = 0 := by
  have m : ∀ x, P.mass ⊤ x = 1 := by
    intro x
    simpa [mass,show ∀ y, (⊤ : Setoid Ω) x y from fun y => trivial] using P.total
  simp [H,avg,m]

theorem H_mono (P : Law Ω) {S T : Setoid Ω} (h : S ≤ T) :
    P.H T ≤ P.H S := by
  apply neg_le_neg
  apply avg_le
  intro x hx
  apply Real.log_le_log (P.mass_pos S hx)
  unfold mass
  apply sum_le_sum
  intro y _
  split
  · rename_i hs
    simp [h hs]
  · split
    · exact P.nn y
    exact le_rfl


def joint (P : Law Ω) (S : Setoid Ω) (x y : Ω) : ℝ :=
  if S x y then P.wt x * P.wt y / P.mass S x else 0

theorem joint_symm (P : Law Ω) (S : Setoid Ω) (x y : Ω) :
    P.joint S x y = P.joint S y x := by
  unfold joint
  by_cases h : S x y
  · simp [h,S.iseqv.symm h,P.mass_congr h,mul_comm]
  simp [h,mt S.iseqv.symm h]

theorem joint_row (P : Law Ω) (S : Setoid Ω) (x : Ω) :
    ∑ y, P.joint S x y = P.wt x := by
  rcases (P.nn x).eq_or_lt with he|he
  · simp [joint,← he]
  calc
    _ = P.wt x * P.mass S x / P.mass S x := by
      unfold mass
      simp only [mul_sum, sum_div]
      apply sum_congr rfl
      intro y _
      unfold joint mass
      split <;> simp
    _ = _ := mul_div_cancel_right₀ _ (P.mass_pos S he).ne'

def coupled (P : Law Ω) (S : Setoid Ω) : Law (Ω × Ω) where
  wt x := P.joint S x.1 x.2
  nn x := by
    unfold joint
    split
    · exact div_nonneg (mul_nonneg (P.nn _) (P.nn _)) (P.mass_nn _ _)
    exact le_rfl
  total := by rw [Fintype.sum_prod_type]; simpa [joint_row] using P.total

theorem support (P : Law Ω) (S : Setoid Ω) {x y : Ω}
    (h : 0 < (P.coupled S).wt (x,y)) : S x y ∧ 0 < P.wt x ∧ 0 < P.wt y := by
  change 0 < P.joint S x y at h
  rcases (P.nn x).eq_or_lt with hx|hx
  · simp [joint,← hx] at h
  rcases (P.nn y).eq_or_lt with hy|hy
  · simp [joint,← hy] at h
  refine ⟨?_,hx,hy⟩
  by_contra hn
  simp [joint,hn] at h

theorem avg_left (P : Law Ω) (S : Setoid Ω) (f : Ω → ℝ) :
    (P.coupled S).avg (fun u => f u.1) = P.avg f := by
  unfold avg
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => by
    change ∑ y, P.joint S x y * f x = _
    rw [← sum_mul, joint_row]

theorem avg_right (P : Law Ω) (S : Setoid Ω) (f : Ω → ℝ) :
    (P.coupled S).avg (fun u => f u.2) = P.avg f := by
  unfold avg
  rw [Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun y _ => by
    change ∑ x, P.joint S x y * f y = _
    simp only [joint_symm P S _ y, ← sum_mul, joint_row]


omit [Fintype Ω] in
theorem prod_test (A B : Setoid Ω) (x y u v : Ω) :
    (A.prod B) (x,y) (u,v) ↔ A x u ∧ B y v := Iff.rfl

theorem mass_tensor (P : Law Ω) {A B S : Setoid Ω} (ha : A ≤ S) (hb : B ≤ S)
    {x y : Ω} (h : S x y) :
    (P.coupled S).mass (A.prod B) (x,y) = P.mass A x * P.mass B y / P.mass S x := by
  unfold mass
  rw [Fintype.sum_prod_type, sum_mul, sum_div]
  apply sum_congr rfl
  intro u _
  rw [mul_sum, sum_div]
  apply sum_congr rfl
  intro v _
  simp only [prod_test, coupled]
  by_cases a : A x u
  · by_cases b : B y v
    · have hs : S u v := S.iseqv.trans (S.iseqv.symm (ha a)) (S.iseqv.trans h (hb b))
      have e := P.mass_congr (ha a)
      unfold mass at e
      simp [a,b,joint,hs,mass,e]
    · simp [b]
  · simp [a]

theorem tensor (P : Law Ω) {A B S : Setoid Ω} (ha : A ≤ S) (hb : B ≤ S) :
    (P.coupled S).H (A.prod B) = P.H A + P.H B - P.H S := by
  have e : (P.coupled S).avg (fun z => Real.log ((P.coupled S).mass (A.prod B) z)) =
      (P.coupled S).avg (fun z =>
        (Real.log (P.mass A z.1) + Real.log (P.mass B z.2)) - Real.log (P.mass S z.1)) := by
    apply avg_congr
    rintro ⟨x,y⟩ hz
    obtain ⟨h,hx,hy⟩ := P.support S hz
    have a := (P.mass_pos A hx).ne'
    have b := (P.mass_pos B hy).ne'
    rw [mass_tensor P ha hb h, Real.log_div (mul_ne_zero a b) (P.mass_pos S hx).ne',
      Real.log_mul a b]
  unfold H
  rw [e, avg_sub, avg_add, P.avg_left S (fun x => Real.log (P.mass A x)),
    P.avg_right S (fun x => Real.log (P.mass B x)), P.avg_left S (fun x => Real.log (P.mass S x))]
  ring

theorem H_left (P : Law Ω) (S A : Setoid Ω) :
    (P.coupled S).H (Setoid.comap Prod.fst A) = P.H A := by
  have e : ∀ z, (P.coupled S).mass (Setoid.comap Prod.fst A) z = P.mass A z.1 := by
    intro z
    unfold mass
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    change ∑ y, (if A z.1 x then P.joint S x y else 0) = _
    by_cases h : A z.1 x <;> simp [h,joint_row]
  simp only [H,e,P.avg_left S (fun x => Real.log (P.mass A x))]

theorem H_symm (P : Law Ω) (S A B : Setoid Ω) :
    (P.coupled S).H (A.prod B) = (P.coupled S).H (B.prod A) := by
  have e : ∀ x y, (P.coupled S).mass (A.prod B) (x,y) =
      (P.coupled S).mass (B.prod A) (y,x) := by
    intro x y
    apply sum_equiv (Equiv.prodComm Ω Ω) (by simp)
    rintro ⟨u,v⟩ _
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, prod_test,coupled]
    simp only [and_comm,P.joint_symm S u v]
  apply congrArg Neg.neg
  apply sum_equiv (Equiv.prodComm Ω Ω) (by simp)
  rintro ⟨x,y⟩ _
  simp only [e,Equiv.prodComm_apply, Prod.swap_prod_mk]
  exact congrArg (· * _) (P.joint_symm S x y)


omit [Fintype Γ] in
theorem class_total (P : Law Ω) (S : Setoid Γ) (f : Ω → Γ) (y : Γ) :
    (∑ x, if S (f x) y then P.wt x / P.mass (Setoid.comap f S) x else 0) ≤ 1 := by
  by_cases h : ∃ x, S (f x) y
  · obtain ⟨u,hu⟩ := h
    let A := Setoid.comap f S
    calc
      _ = P.mass A u / P.mass A u := by
        unfold mass
        rw [sum_div]
        apply sum_congr rfl
        intro x _
        have e : S (f x) y ↔ A u x :=
          ⟨fun hx => S.iseqv.trans hu (S.iseqv.symm hx),
           fun hx => S.iseqv.trans (S.iseqv.symm hx) hu⟩
        by_cases hx : A u x
        · have m := P.mass_congr hx
          unfold mass at m
          simp only [e,m,hx,A]
          simp_all only [↓reduceIte]
        · simp [e,hx]
      _ ≤ 1 := by
        rcases (P.mass_nn A u).eq_or_lt with he|he
        · simp [← he]
        simp [he.ne']
  push Not at h
  simp [h]

theorem ratio_le (P : Law Ω) (Q : Law Γ) (S : Setoid Γ) (f : Ω → Γ) :
    P.avg (fun x => Q.mass S (f x) / P.mass (Setoid.comap f S) x) ≤ 1 := by
  calc
    _ = ∑ x, ∑ y, Q.wt y *
        (if S (f x) y then P.wt x / P.mass (Setoid.comap f S) x else 0) := by
      apply sum_congr rfl
      intro x _
      dsimp only
      unfold mass
      rw [sum_div, mul_sum]
      apply sum_congr rfl
      intro y _
      split <;> ring
    _ ≤ _ := by
      rw [sum_comm,← Q.total]
      apply sum_le_sum
      intro y _
      rw [← mul_sum]
      exact mul_le_of_le_one_right (Q.nn y) (P.class_total S f y)

theorem cross_entropy (P : Law Ω) (Q : Law Γ) (S : Setoid Γ) (f : Ω → Γ)
    (h : ∀ x, 0 < P.wt x → 0 < Q.mass S (f x)) :
    P.H (Setoid.comap f S) ≤ -P.avg (fun x => Real.log (Q.mass S (f x))) := by
  let A := Setoid.comap f S
  apply neg_le_neg
  apply sub_nonpos.mp
  rw [← avg_sub]
  apply le_trans (b := P.avg (fun x => Q.mass S (f x) / P.mass A x - 1))
  · apply avg_le
    intro x hx
    rw [← Real.log_div (h x hx).ne' (P.mass_pos A hx).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (h x hx) (P.mass_pos A hx))
  rw [avg_sub]
  have e : P.avg (fun _ => 1) = 1 := by simp [avg, P.total]
  rw [e]
  exact sub_nonpos.mpr (P.ratio_le Q S f)


/-- Strong subadditivity, valid for any explicitly given common coarsening. -/
theorem shannon (P : Law Ω) {A B S : Setoid Ω} (ha : A ≤ S) (hb : B ≤ S) :
    P.H (A ⊓ B) + P.H S ≤ P.H A + P.H B := by
  let δ : Ω → Ω × Ω := fun x => (x,x)
  have cross := P.cross_entropy (P.coupled S) (A.prod B) δ (by
    intro x hx
    rw [mass_tensor P ha hb (S.iseqv.refl x)]
    exact div_pos (mul_pos (P.mass_pos A hx) (P.mass_pos B hx)) (P.mass_pos S hx))
  have e : P.avg (fun x => Real.log ((P.coupled S).mass (A.prod B) (δ x))) =
      P.avg (fun x =>
        (Real.log (P.mass A x) + Real.log (P.mass B x)) - Real.log (P.mass S x)) := by
    apply P.avg_congr
    intro x hx
    have a := (P.mass_pos A hx).ne'
    have b := (P.mass_pos B hx).ne'
    rw [mass_tensor P ha hb (S.iseqv.refl x), Real.log_div (mul_ne_zero a b) (P.mass_pos S hx).ne',
      Real.log_mul a b]
  rw [e,avg_sub,avg_add] at cross
  have he : Setoid.comap δ (A.prod B) = A ⊓ B := rfl
  rw [he] at cross
  unfold H at *
  linarith only [cross]

end Law
end
end SeventhInfo

namespace SeventhInfo
open Finset
open scoped Classical
noncomputable section

namespace Law
variable {Ω : Type} [Fintype Ω]

theorem H_congr (P : Law Ω) {S T : Setoid Ω}
    (h : ∀ x y, 0 < P.wt x → 0 < P.wt y → (S x y ↔ T x y)) :
    P.H S = P.H T := by
  apply congrArg Neg.neg
  apply P.avg_congr
  intro x hx
  apply congrArg Real.log
  apply sum_congr rfl
  intro y _
  rcases (P.nn y).eq_or_lt with he|he
  · simp [← he]
  · simp only [h x y hx he]

theorem on_base (P : Law Ω) {S A C : Setoid Ω} (B : Setoid Ω) (h : S ≤ C) :
    (P.coupled S).H ((A ⊓ C).prod B) = (P.coupled S).H (A.prod (B ⊓ C)) := by
  apply H_congr
  rintro ⟨x,y⟩ ⟨u,v⟩ hxy huv
  have h₁ := h (P.support S hxy).1
  have h₂ := h (P.support S huv).1
  change (A x u ∧ C x u) ∧ B y v ↔ A x u ∧ (B y v ∧ C y v)
  have e : C x u ↔ C y v :=
    ⟨fun a => C.iseqv.trans (C.iseqv.symm h₁) (C.iseqv.trans a h₂),
     fun a => C.iseqv.trans h₁ (C.iseqv.trans a (C.iseqv.symm h₂))⟩
  tauto

theorem exchange (P : Law Ω) {S C : Setoid Ω} (A B : Setoid Ω) (h : S ≤ C) :
    (P.coupled S).H ((A ⊓ C).prod B) = (P.coupled S).H ((B ⊓ C).prod A) := by
  rw [P.on_base B h, P.H_symm S]

theorem old (P : Law Ω) (S A : Setoid Ω) :
    (P.coupled S).H (A.prod ⊤) = P.H A := by
  have e : A.prod (⊤ : Setoid Ω) = Setoid.comap Prod.fst A := by
    apply Setoid.ext
    intro x y
    exact ⟨fun a => a.1, fun a => ⟨a,trivial⟩⟩
  rw [e, H_left]

theorem independent (P : Law Ω) (S A B : Setoid Ω) :
    (P.coupled S).H ((A ⊓ S).prod B) + (P.coupled S).H (S.prod ⊤) =
      (P.coupled S).H ((A ⊓ S).prod ⊤) + (P.coupled S).H (S.prod B) := by
  have e := P.on_base (A := A ⊓ S) B (le_refl S)
  rw [inf_assoc, inf_idem] at e
  have u := P.exchange (S := S) ⊤ B (le_refl S)
  rw [top_inf_eq, P.old] at u
  rw [P.old, P.old, e,u,P.tensor inf_le_right inf_le_right]
  ring

end Law


/-- A bit mask names an arbitrary joint observation. Union is bitwise OR. -/
structure Family (Ω : Type) where
  obs : ℕ → Setoid Ω
  zero : obs 0 = ⊤
  join : ∀ a b, obs (a ||| b) = obs a ⊓ obs b

structure Selector where
  apply : ℕ → ℕ
  zero : apply 0 = 0
  join : ∀ a b, apply (a ||| b) = apply a ||| apply b

def bit (i m : ℕ) : Selector where
  apply a := if a.testBit i then m else 0
  zero := by simp
  join a b := by
    rw [Nat.testBit_or]
    cases a.testBit i <;> cases b.testBit i <;> simp

def both (s t : Selector) : Selector where
  apply a := s.apply a ||| t.apply a
  zero := by simp [s.zero, t.zero]
  join a b := by
    rw [s.join,t.join]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or]
    ac_rfl

namespace Family
variable {Ω : Type}

theorem finer (D : Family Ω) {a b : ℕ} (h : a ||| b = a) :
    D.obs a ≤ D.obs b := by
  simpa only [← D.join, h] using
    (show D.obs a ⊓ D.obs b ≤ D.obs b from inf_le_right)

def paired (D : Family Ω) (old : ℕ) (s : Selector) : Family (Ω × Ω) where
  obs a := (D.obs (a &&& old)).prod (D.obs (s.apply a))
  zero := by
    rw [Nat.zero_and, s.zero, D.zero]
    apply Setoid.ext
    exact fun _ _ => ⟨fun _ => trivial, fun _ => ⟨trivial,trivial⟩⟩
  join a b := by
    rw [Nat.and_or_distrib_right,s.join,D.join,D.join]
    apply Setoid.ext
    intro x y
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

end Family

def Entropic (h : ℕ → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (P : Law Ω) (D : Family Ω), h = fun a => P.H (D.obs a)

theorem Entropic.zero {h : ℕ → ℝ} (e : Entropic h) : h 0 = 0 := by
  obtain ⟨Ω,_,P,D,rfl⟩ := e
  simp only [D.zero,P.H_top]

theorem Entropic.mono {h : ℕ → ℝ} (e : Entropic h) (a b : ℕ)
    (hab : a ||| b = a) : h b ≤ h a := by
  obtain ⟨Ω,_,P,D,rfl⟩ := e
  exact P.H_mono (D.finer hab)

theorem Entropic.submod {h : ℕ → ℝ} (e : Entropic h) (a b c d : ℕ)
    (hac : a ||| c = a) (hbc : b ||| c = b) (hd : a ||| b = d) :
    h a + h b - h c - h d ≥ 0 := by
  obtain ⟨Ω,_,P,D,rfl⟩ := e
  have t := P.shannon (D.finer hac) (D.finer hbc)
  rw [← D.join,hd] at t
  dsimp only
  linarith

/-- Only the coordinates below lim will be used. Keeping this bound explicit
allows arbitrarily many further extension steps. -/
structure Copy (h : ℕ → ℝ) (old z lim : ℕ) (s : Selector) : Prop where
  swap : ∀ x y w : ℕ, x < lim → y < lim → z ||| w = z →
    x &&& old = s.apply y ||| w → y &&& old = s.apply x ||| w → h x - h y = 0
  split : ∀ x y d : ℕ, x < lim → y < lim → z < lim → d < lim →
    x &&& old = z → y &&& old = y → y ||| z = y → s.apply y = 0 → x ||| y = d →
    h x + h y - h z - h d = 0

theorem Copy.lift {h g : ℕ → ℝ} {old z lim : ℕ} {s : Selector}
    (c : Copy h old z lim s) (e : ∀ i, i < lim → g i = h i) : Copy g old z lim s where
  swap x y w hx hy hw ha hb := by
    rw [e x hx,e y hy]
    exact c.swap x y w hx hy hw ha hb
  split x y d hx hy hz hd ha hb he hu hv := by
    rw [e x hx,e y hy,e z hz,e d hd]
    exact c.split x y d hx hy hz hd ha hb he hu hv

theorem Entropic.extend {h : ℕ → ℝ} (e : Entropic h)
    (n z lim : ℕ) (s : Selector) (hz : z < 2^n)
    (hs : ∀ a, a < 2^n → s.apply a = 0) :
    ∃ g, Entropic g ∧ (∀ a, a < 2^n → g a = h a) ∧ Copy g (2^n-1) z lim s := by
  obtain ⟨Ω,_,P,D,rfl⟩ := e
  let Q := P.coupled (D.obs z)
  let F := D.paired (2^n-1) s
  refine ⟨fun a => Q.H (F.obs a), ⟨Ω × Ω, inferInstance,Q,F,rfl⟩, ?_, ?_⟩
  · intro a ha
    simp only [F,Q,Family.paired,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt ha,
      hs a ha,D.zero,P.old]
  refine ⟨?_,?_⟩
  · intro x y w _ _ hw ha hb
    simp only [Q,F,Family.paired,ha,hb,D.join]
    rw [P.exchange _ _ (D.finer hw),sub_self]
  · intro x y d _ _ _ _ ha hb he hu hv
    have le := D.finer he
    have hd : d &&& (2^n-1) = y := by
      rw [← hv,Nat.and_or_distrib_right,ha,hb,Nat.or_comm,he]
    have hf : s.apply d = s.apply x := by rw [← hv,s.join,hu,Nat.or_zero]
    have hz' : z &&& (2^n-1) = z := by
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hz]
    have t := P.independent (D.obs z) (D.obs y) (D.obs (s.apply x))
    rw [inf_eq_left.mpr le] at t
    simp only [Q,F,Family.paired,ha,hb,hu,hd,hf,hz',hs z hz,D.zero]
    linarith only [t]


theorem Entropic.grow {h : ℕ → ℝ} (e : Entropic h)
    (n z lim : ℕ) (s : Selector) (hz : z < 2^n) (hs : s.apply (2^n-1) = 0) :
    ∃ g, Entropic g ∧ (∀ a, a < 2^n → g a = h a) ∧ Copy g (2^n-1) z lim s := by
  apply e.extend n z lim s hz
  intro a ha
  have ha' : a &&& (2^n-1) = a := by
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt ha]
  have eq : a ||| (2^n-1) = (2^n-1) := by
    rw [← ha']
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or,Nat.testBit_and]
    cases (2^n-1).testBit i <;> simp
  have e := s.join a (2^n-1)
  rw [eq,hs,Nat.or_zero] at e
  exact e.symm

theorem Entropic.drop {h : ℕ → ℝ} (e : Entropic h) (a b : ℕ)
    (hab : a ||| b = a) : h a - h b ≥ 0 := sub_nonneg.mpr (e.mono a b hab)

end
end SeventhInfo

/-!
A kernel-checkable linear certificate for sums of sparse inequalities.
Both sides are packed in base 65536. Each derivation carries a pointwise
upper bound on the multiplicities, checked before unpacking. All numerical
comparisons are on naturals, with no floating-point reasoning.
-/
namespace SeventhRadix
open Finset
noncomputable section

def radix : ℕ := 65536

theorem prefix_lt (f : ℕ → ℕ) (hf : ∀ i, f i < radix) (n : ℕ) :
    ∑ i ∈ range n, f i * radix^i < radix^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ,mul_comm (radix^n)]
    apply lt_of_lt_of_le (Nat.add_lt_add_right ih _)
    rw [← one_add_mul]
    apply Nat.mul_le_mul_right
    rw [add_comm]
    exact hf n

theorem prefix_unique (f g : ℕ → ℕ) (hf : ∀ i, f i < radix) (hg : ∀ i, g i < radix)
    (n : ℕ) (e : ∑ i ∈ range n, f i * radix^i = ∑ i ∈ range n, g i * radix^i) :
    ∀ i ∈ range n, f i = g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ] at e
    have t := congrArg (fun z => z / radix^n) e
    have hn : 0 < radix^n := pow_pos (by decide : 0 < radix) _
    rw [Nat.add_mul_div_right _ _ hn,Nat.add_mul_div_right _ _ hn,
      Nat.div_eq_of_lt (prefix_lt f hf n),Nat.div_eq_of_lt (prefix_lt g hg n),
      zero_add, zero_add] at t
    rw [t] at e
    intro i hi
    rw [range_add_one,mem_insert] at hi
    rcases hi with rfl|h
    · exact t
    · exact ih (Nat.add_right_cancel e) _ h

def Packing (h : ℕ → ℝ) (b k : ℕ) (x : ℝ) : Prop :=
  ∃ f : ℕ →₀ ℕ, (∀ i, f i ≤ b) ∧ f.sum (fun i q => q * radix^i) = k ∧
    f.sum (fun i q => (q : ℝ) * h i) = x

variable {h : ℕ → ℝ} {a b k l : ℕ} {x y : ℝ}

def place (i : ℕ) : ℕ :=
  radix^(i % 128) * (radix^128)^(i / 128)

theorem place_eq (i : ℕ) : place i = radix^i := by
  unfold place
  rw [← pow_mul,← pow_add,Nat.mod_add_div]

theorem W (h : ℕ → ℝ) (i q : ℕ) : Packing h q (q * place i) (q * h i) := by
  rw [place_eq]
  refine ⟨Finsupp.single i q, ?_, Finsupp.sum_single_index (zero_mul _),
    Finsupp.sum_single_index (by simp)⟩
  intro j
  simp only [Finsupp.single_apply]
  split <;> simp

theorem Packing.add (u : Packing h a k x) (v : Packing h b l y) :
    Packing h (a+b) (k+l) (x+y) := by
  obtain ⟨f,hf,rfl,rfl⟩ := u
  obtain ⟨g,hg,rfl,rfl⟩ := v
  refine ⟨f+g,fun i => Nat.add_le_add (hf i) (hg i), ?_, ?_⟩
  · exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  · exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

theorem Packing.unique (u : Packing h a k x) (v : Packing h b l y)
    (ha : a < radix) (hb : b < radix) (hk : k = l) : x = y := by
  obtain ⟨f,hf,rfl,rfl⟩ := u
  obtain ⟨g,hg,rfl,rfl⟩ := v
  obtain ⟨n,hn⟩ := exists_nat_subset_range (f.support ∪ g.support)
  have sf := Subset.trans (subset_union_left (s₁ := f.support) (s₂ := g.support)) hn
  have sg := Subset.trans (subset_union_right (s₁ := f.support) (s₂ := g.support)) hn
  rw [f.sum_of_support_subset sf _ (by intros; simp),
    g.sum_of_support_subset sg _ (by intros; simp)] at hk ⊢
  have e := prefix_unique f g (fun i => (hf i).trans_lt ha)
    (fun i => (hg i).trans_lt hb) n hk
  exact sum_congr rfl fun i hi => by rw [e i hi]


def Claim (h : ℕ → ℝ) (b k l : ℕ) : Prop :=
  ∃ x y : ℝ, Packing h b k x ∧ Packing h b l y ∧ y ≤ x

theorem Claim.add {p q : ℕ} (u : Claim h a k l) (v : Claim h b p q) :
    Claim h (a+b) (k+p) (l+q) := by
  obtain ⟨u',v',hu,hv,he⟩ := u
  obtain ⟨w,z,hw,hz,hf⟩ := v
  exact ⟨u'+w,v'+z,hu.add hw,hv.add hz,add_le_add he hf⟩

theorem Claim.finish {c p q : ℕ} (t : Claim h c p q)
    (u : Packing h a k x) (v : Packing h b l y)
    (ha : c+b < radix) (hb : c+a < radix) (he : p+l = q+k) : y ≤ x := by
  obtain ⟨r,s,hr,hs,e⟩ := t
  have ht := (hr.add v).unique (hs.add u) ha hb he
  linarith only [ht,e]

def two (q i j : ℕ) := q * place i + q * place j

theorem pos (q : ℕ) {i j r s : ℕ} (e : h i + h j - h r - h s ≥ 0) :
    Claim h (q+q) (two q i j) (two q r s) := by
  refine ⟨_,_,(W h i q).add (W h j q),(W h r q).add (W h s q),?_⟩
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem fwd (q : ℕ) {i j r s : ℕ} (e : h i + h j - h r - h s = 0) :
    Claim h (q+q) (two q i j) (two q r s) :=
  pos q (ge_of_eq e)

theorem rev (q : ℕ) {i j r s : ℕ} (e : h i + h j - h r - h s = 0) :
    Claim h (q+q) (two q r s) (two q i j) :=
  pos q (by linarith)

theorem single (q : ℕ) {i r : ℕ} (e : h i - h r ≥ 0) :
    Claim h q (q * place i) (q * place r) :=
  ⟨_,_, W h i q,W h r q,mul_le_mul_of_nonneg_left (sub_nonneg.mp e) (by positivity)⟩

theorem plus (q : ℕ) {i r : ℕ} (e : h i - h r = 0) :
    Claim h q (q * place i) (q * place r) :=
  single q (ge_of_eq e)

theorem minus (q : ℕ) {i r : ℕ} (e : h i - h r = 0) :
    Claim h q (q * place r) (q * place i) :=
  single q (by linarith)

end
end SeventhRadix

namespace SeventhInfo
open SeventhRadix
noncomputable section

/- The copy program is
(e,f) = (b,d)|ac;  (g,h) = (a,d)|bc;  (i,j) = (a,f)|ce;  k = c|behj;  l = c|abfh.
Coordinates are numbered from the low bit, in the order a b c d e f g h i j k l.
57 elementary inequalities and 72 equality terms; all weights are checked by SeventhRadix. -/
set_option maxHeartbeats 3500000 in
theorem cert {h : ℕ → ℝ} (e : Entropic h)
    (c0 : Copy h 15 5 64 (both (bit 4 2) (bit 5 8)))
    (c1 : Copy h 63 6 256 (both (bit 6 1) (bit 7 8)))
    (c2 : Copy h 255 20 1024 (both (bit 8 1) (bit 9 32)))
    (c3 : Copy h 1023 658 2048 (bit 10 4))
    (c4 : Copy h 2047 163 4096 (bit 11 4)) :
    2 * h 0 + 12 * h 1 + 16 * h 2 + 2 * h 4 + 22 * h 7 + 6 * h 11 + 14 * h 12 + 4 * h 14 ≤
    14 * h 3 + 16 * h 5 + 20 * h 6 + 2 * h 8 + 8 * h 9 + 12 * h 10 + 4 * h 13 + 2 * h 15 := by
  have t :=
    (((((((((single 4 (e.drop 4095 4087 rfl)).add
           (single 4 (e.drop 4095 4031 rfl))).add
          (pos 3 (e.submod 13 14 12 15 rfl rfl rfl))).add
         ((pos 2 (e.submod 2161 2162 2160 2163 rfl rfl rfl)).add
          (pos 2 (e.submod 2257 2258 2256 2259 rfl rfl rfl)))).add
        (((pos 2 (e.submod 19 22 18 23 rfl rfl rfl)).add
          (pos 2 (e.submod 211 214 210 215 rfl rfl rfl))).add
         ((pos 2 (e.submod 101 116 100 117 rfl rfl rfl)).add
          (pos 2 (e.submod 2081 2096 2080 2097 rfl rfl rfl))))).add
       ((((pos 2 (e.submod 37 100 36 101 rfl rfl rfl)).add
          (pos 2 (e.submod 2065 2128 2064 2129 rfl rfl rfl))).add
         ((pos 4 (e.submod 3 130 2 131 rfl rfl rfl)).add
          (pos 2 (e.submod 2129 2256 2128 2257 rfl rfl rfl)))).add
        (((pos 2 (e.submod 115 117 113 119 rfl rfl rfl)).add
          (pos 1 (e.submod 850 852 848 854 rfl rfl rfl))).add
         ((pos 2 (e.submod 3 17 1 19 rfl rfl rfl)).add
          (pos 1 (e.submod 1090 1104 1088 1106 rfl rfl rfl)))))).add
      (((((pos 1 (e.submod 1410 1424 1408 1426 rfl rfl rfl)).add
          (pos 2 (e.submod 2146 2160 2144 2162 rfl rfl rfl))).add
         ((pos 4 (e.submod 3 33 1 35 rfl rfl rfl)).add
          (pos 2 (e.submod 2114 2144 2112 2146 rfl rfl rfl)))).add
        (((pos 1 (e.submod 390 452 388 454 rfl rfl rfl)).add
          (pos 1 (e.submod 1154 1216 1152 1218 rfl rfl rfl))).add
         ((pos 2 (e.submod 2178 2240 2176 2242 rfl rfl rfl)).add
          (pos 1 (e.submod 134 388 132 390 rfl rfl rfl))))).add
       ((((pos 1 (e.submod 1106 1360 1104 1362 rfl rfl rfl)).add
          (pos 2 (e.submod 146 656 144 658 rfl rfl rfl))).add
         ((pos 1 (e.submod 1362 1872 1360 1874 rfl rfl rfl)).add
          (pos 2 (e.submod 4 8 0 12 rfl rfl rfl)))).add
        (((pos 1 (e.submod 454 466 450 470 rfl rfl rfl)).add
          (pos 2 (e.submod 84 112 80 116 rfl rfl rfl))).add
         ((pos 3 (e.submod 20 68 4 84 rfl rfl rfl)).add
          (pos 1 (e.submod 1426 1474 1410 1490 rfl rfl rfl))))))).add
     ((((((pos 2 (e.submod 18 130 2 146 rfl rfl rfl)).add
          (pos 1 (e.submod 1296 1408 1280 1424 rfl rfl rfl))).add
         ((pos 1 (e.submod 1552 1792 1536 1808 rfl rfl rfl)).add
          (pos 2 (e.submod 17 2049 1 2065 rfl rfl rfl)))).add
        (((pos 2 (e.submod 210 2242 194 2258 rfl rfl rfl)).add
          (pos 2 (e.submod 48 80 16 112 rfl rfl rfl))).add
         ((pos 4 (e.submod 35 131 3 163 rfl rfl rfl)).add
          (pos 2 (e.submod 48 2064 16 2096 rfl rfl rfl))))).add
       ((((pos 2 (e.submod 243 2259 211 2291 rfl rfl rfl)).add
          (pos 1 (e.submod 196 388 132 452 rfl rfl rfl))).add
         ((pos 1 (e.submod 66 1026 2 1090 rfl rfl rfl)).add
          (pos 1 (e.submod 848 1808 784 1872 rfl rfl rfl)))).add
        (((pos 2 (e.submod 66 2050 2 2114 rfl rfl rfl)).add
          (pos 2 (e.submod 113 2097 49 2161 rfl rfl rfl))).add
         ((pos 1 (e.submod 132 260 4 388 rfl rfl rfl)).add
          (pos 2 (e.submod 144 528 16 656 rfl rfl rfl)))))).add
      (((((pos 1 (e.submod 192 1088 64 1216 rfl rfl rfl)).add
          (pos 1 (e.submod 978 1874 850 2002 rfl rfl rfl))).add
         ((pos 2 (e.submod 192 2112 64 2240 rfl rfl rfl)).add
          (pos 2 (e.submod 243 2163 115 2291 rfl rfl rfl)))).add
        (((pos 1 (e.submod 272 1040 16 1296 rfl rfl rfl)).add
          (pos 1 (e.submod 450 1218 194 1474 rfl rfl rfl))).add
         ((pos 1 (e.submod 768 1280 256 1792 rfl rfl rfl)).add
          (pos 1 (e.submod 978 1490 466 2002 rfl rfl rfl))))).add
       ((((fwd 8 (c4.split 2211 2047 4095 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (rev 4 (c4.split 2211 2039 4087 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl))).add
         ((rev 4 (c4.split 2211 1983 4031 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (rev 4 (c4.split 2211 243 2291 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)))).add
        (((plus 4 (c4.swap 2211 167 163 (by decide) (by decide) rfl rfl rfl)).add
          (minus 2 (c4.swap 2178 134 130 (by decide) (by decide) rfl rfl rfl))).add
         ((plus 2 (c4.swap 2176 132 128 (by decide) (by decide) rfl rfl rfl)).add
          (minus 2 (c4.swap 2081 37 33 (by decide) (by decide) rfl rfl rfl)))))))).add
    (((((((plus 2 (c4.swap 2080 36 32 (by decide) (by decide) rfl rfl rfl)).add
          (minus 2 (c4.swap 2050 6 2 (by decide) (by decide) rfl rfl rfl))).add
         ((minus 2 (c4.swap 2049 5 1 (by decide) (by decide) rfl rfl rfl)).add
          (fwd 8 (c3.split 1682 1023 2047 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)))).add
        (((rev 4 (c3.split 1682 1015 2039 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (rev 2 (c3.split 1682 978 2002 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl))).add
         ((rev 4 (c3.split 1682 959 1983 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (plus 2 (c3.swap 1682 662 658 (by decide) (by decide) rfl rfl rfl))))).add
       ((((minus 1 (c3.swap 1552 532 528 (by decide) (by decide) rfl rfl rfl)).add
          (plus 1 (c3.swap 1536 516 512 (by decide) (by decide) rfl rfl rfl))).add
         ((minus 1 (c3.swap 1154 134 130 (by decide) (by decide) rfl rfl rfl)).add
          (plus 1 (c3.swap 1152 132 128 (by decide) (by decide) rfl rfl rfl)))).add
        (((minus 1 (c3.swap 1040 20 16 (by decide) (by decide) rfl rfl rfl)).add
          (minus 1 (c3.swap 1026 6 2 (by decide) (by decide) rfl rfl rfl))).add
         ((fwd 8 (c2.split 788 255 1023 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (rev 4 (c2.split 788 247 1015 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)))))).add
      (((((rev 4 (c2.split 788 191 959 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (rev 1 (c2.split 788 86 854 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl))).add
         ((fwd 1 (c2.split 788 84 852 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (rev 2 (c2.split 532 150 662 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)))).add
        (((rev 1 (c2.split 276 214 470 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (plus 1 (c2.swap 784 49 16 (by decide) (by decide) rfl rfl rfl))).add
         ((minus 1 (c2.swap 768 33 0 (by decide) (by decide) rfl rfl rfl)).add
          (plus 1 (c2.swap 532 52 20 (by decide) (by decide) rfl rfl rfl))))).add
       ((((minus 2 (c2.swap 528 48 16 (by decide) (by decide) rfl rfl rfl)).add
          (plus 1 (c2.swap 516 36 4 (by decide) (by decide) rfl rfl rfl))).add
         ((plus 1 (c2.swap 276 21 20 (by decide) (by decide) rfl rfl rfl)).add
          (minus 1 (c2.swap 272 17 16 (by decide) (by decide) rfl rfl rfl)))).add
        (((minus 1 (c2.swap 260 5 4 (by decide) (by decide) rfl rfl rfl)).add
          (plus 1 (c2.swap 256 1 0 (by decide) (by decide) rfl rfl rfl))).add
         ((fwd 8 (c1.split 198 63 255 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (rev 4 (c1.split 198 55 247 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl))))))).add
     ((((((rev 2 (c1.split 198 23 215 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (fwd 1 (c1.split 198 22 214 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl))).add
         ((rev 4 (c1.split 134 63 191 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (rev 4 (c1.split 134 39 167 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)))).add
        (((rev 2 (c1.split 134 22 150 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (rev 2 (c1.split 70 55 119 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl))).add
         ((rev 1 (c1.split 70 22 86 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (minus 3 (c1.swap 198 15 6 (by decide) (by decide) rfl rfl rfl))))).add
       ((((minus 1 (c1.swap 196 13 4 (by decide) (by decide) rfl rfl rfl)).add
          (plus 3 (c1.swap 194 11 2 (by decide) (by decide) rfl rfl rfl))).add
         ((minus 3 (c1.swap 192 9 0 (by decide) (by decide) rfl rfl rfl)).add
          (plus 6 (c1.swap 134 14 6 (by decide) (by decide) rfl rfl rfl)))).add
        (((plus 4 (c1.swap 132 12 4 (by decide) (by decide) rfl rfl rfl)).add
          (minus 6 (c1.swap 130 10 2 (by decide) (by decide) rfl rfl rfl))).add
         ((plus 3 (c1.swap 70 7 6 (by decide) (by decide) rfl rfl rfl)).add
          (minus 3 (c1.swap 68 5 4 (by decide) (by decide) rfl rfl rfl)))))).add
      (((((minus 3 (c1.swap 66 3 2 (by decide) (by decide) rfl rfl rfl)).add
          (plus 3 (c1.swap 64 1 0 (by decide) (by decide) rfl rfl rfl))).add
         ((fwd 4 (c0.split 53 15 63 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (rev 6 (c0.split 53 7 55 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)))).add
        (((rev 4 (c0.split 37 7 39 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl)).add
          (rev 4 (c0.split 21 7 23 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl))).add
         ((plus 2 (c0.swap 53 15 5 (by decide) (by decide) rfl rfl rfl)).add
          (plus 1 (c0.swap 52 14 4 (by decide) (by decide) rfl rfl rfl))))).add
       ((((plus 3 (c0.swap 49 11 1 (by decide) (by decide) rfl rfl rfl)).add
          (minus 6 (c0.swap 48 10 0 (by decide) (by decide) rfl rfl rfl))).add
         ((plus 5 (c0.swap 36 12 4 (by decide) (by decide) rfl rfl rfl)).add
          (minus 5 (c0.swap 33 9 1 (by decide) (by decide) rfl rfl rfl)))).add
        (((plus 5 (c0.swap 21 7 5 (by decide) (by decide) rfl rfl rfl)).add
          (minus 7 (c0.swap 20 6 4 (by decide) (by decide) rfl rfl rfl))).add
         ((minus 5 (c0.swap 17 3 1 (by decide) (by decide) rfl rfl rfl)).add
          (plus 7 (c0.swap 16 2 0 (by decide) (by decide) rfl rfl rfl)))))))))
  have out := t.finish
    ((((W h 3 14).add (W h 5 16)).add ((W h 6 20).add (W h 8 2))).add (((W h 9 8).add (W h 10 12)).add ((W h 13 4).add (W h 15 2))))
    ((((W h 0 2).add (W h 1 12)).add ((W h 2 16).add (W h 4 2))).add (((W h 7 22).add (W h 11 6)).add ((W h 12 14).add (W h 14 4))))
    (by decide) (by decide) rfl
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at out
  simpa only [add_assoc] using out

theorem directional {h : ℕ → ℝ} (e : Entropic h) :
    12 * h 1 + 16 * h 2 + 2 * h 4 + 22 * h 7 + 6 * h 11 + 14 * h 12 + 4 * h 14 ≤
    14 * h 3 + 16 * h 5 + 20 * h 6 + 2 * h 8 + 8 * h 9 + 12 * h 10 + 4 * h 13 + 2 * h 15 := by
  obtain ⟨h1,e1,p0,c0⟩ := e.grow 4 5 64 (both (bit 4 2) (bit 5 8)) (by decide) rfl
  obtain ⟨h2,e2,p1,c1⟩ := e1.grow 6 6 256 (both (bit 6 1) (bit 7 8)) (by decide) rfl
  obtain ⟨h3,e3,p2,c2⟩ := e2.grow 8 20 1024 (both (bit 8 1) (bit 9 32)) (by decide) rfl
  obtain ⟨h4,e4,p3,c3⟩ := e3.grow 10 658 2048 (bit 10 4) (by decide) rfl
  obtain ⟨h5,e5,p4,c4⟩ := e4.grow 11 163 4096 (bit 11 4) (by decide) rfl
  have eq0 : ∀ a, a < 16 → h5 a = h a := by
    intro a ha
    rw [p4 a (by omega), p3 a (by omega), p2 a (by omega), p1 a (by omega), p0 a ha]
  have eq1 : ∀ a, a < 64 → h5 a = h1 a := by
    intro a ha
    rw [p4 a (by omega), p3 a (by omega), p2 a (by omega), p1 a ha]
  have eq2 : ∀ a, a < 256 → h5 a = h2 a := by
    intro a ha
    rw [p4 a (by omega), p3 a (by omega), p2 a ha]
  have eq3 : ∀ a, a < 1024 → h5 a = h3 a := by
    intro a ha
    rw [p4 a (by omega), p3 a ha]
  have eq4 : ∀ a, a < 2048 → h5 a = h4 a := by
    intro a ha
    rw [p4 a ha]
  have t := cert e5 (c0.lift eq1) (c1.lift eq2) (c2.lift eq3) (c3.lift eq4) c4
  rw [eq0 0 (by decide),
    eq0 1 (by decide),
    eq0 2 (by decide),
    eq0 3 (by decide),
    eq0 4 (by decide),
    eq0 5 (by decide),
    eq0 6 (by decide),
    eq0 7 (by decide),
    eq0 8 (by decide),
    eq0 9 (by decide),
    eq0 10 (by decide),
    eq0 11 (by decide),
    eq0 12 (by decide),
    eq0 13 (by decide),
    eq0 14 (by decide),
    eq0 15 (by decide)] at t
  simpa only [e.zero, mul_zero, zero_add] using t


namespace Family

variable {Ω : Type}
def sensor (i : ℕ) (A : Setoid Ω) : Family Ω where
  obs x := if x.testBit i then A else ⊤
  zero := by simp
  join a b := by
    rw [Nat.testBit_or]
    cases a.testBit i <;> cases b.testBit i <;> simp

def joint (A B : Family Ω) : Family Ω where
  obs x := A.obs x ⊓ B.obs x
  zero := by simp only [A.zero, B.zero, inf_idem]
  join a b := by
    rw [A.join,B.join]
    ac_rfl

def four (A B C D : Setoid Ω) : Family Ω :=
  (((sensor 0 A).joint (sensor 1 B)).joint (sensor 2 C)).joint (sensor 3 D)

end Family

variable {Ω : Type} [Fintype Ω]

theorem Law.direction (P : Law Ω) (A B C D : Setoid Ω) :
    12 * P.H A +
      16 * P.H B +
      2 * P.H C +
      22 * P.H (A ⊓ B ⊓ C) +
      6 * P.H (A ⊓ B ⊓ D) +
      14 * P.H (C ⊓ D) +
      4 * P.H (B ⊓ C ⊓ D) ≤
    14 * P.H (A ⊓ B) +
      16 * P.H (A ⊓ C) +
      20 * P.H (B ⊓ C) +
      2 * P.H D +
      8 * P.H (A ⊓ D) +
      12 * P.H (B ⊓ D) +
      4 * P.H (A ⊓ C ⊓ D) +
      2 * P.H (A ⊓ B ⊓ C ⊓ D) := by
  let F := Family.four A B C D
  have r := directional (h := fun a => P.H (F.obs a)) ⟨Ω, inferInstance,P,F,rfl⟩
  change 12 * P.H (A ⊓ ⊤ ⊓ ⊤ ⊓ ⊤) +
      16 * P.H (⊤ ⊓ B ⊓ ⊤ ⊓ ⊤) +
      2 * P.H (⊤ ⊓ ⊤ ⊓ C ⊓ ⊤) +
      22 * P.H (A ⊓ B ⊓ C ⊓ ⊤) +
      6 * P.H (A ⊓ B ⊓ ⊤ ⊓ D) +
      14 * P.H (⊤ ⊓ ⊤ ⊓ C ⊓ D) +
      4 * P.H (⊤ ⊓ B ⊓ C ⊓ D) ≤
    14 * P.H (A ⊓ B ⊓ ⊤ ⊓ ⊤) +
      16 * P.H (A ⊓ ⊤ ⊓ C ⊓ ⊤) +
      20 * P.H (⊤ ⊓ B ⊓ C ⊓ ⊤) +
      2 * P.H (⊤ ⊓ ⊤ ⊓ ⊤ ⊓ D) +
      8 * P.H (A ⊓ ⊤ ⊓ ⊤ ⊓ D) +
      12 * P.H (⊤ ⊓ B ⊓ ⊤ ⊓ D) +
      4 * P.H (A ⊓ ⊤ ⊓ C ⊓ D) +
      2 * P.H (A ⊓ B ⊓ C ⊓ D) at r
  simpa only [inf_top_eq, top_inf_eq] using r


def Law.CMI (P : Law Ω) (A B S : Setoid Ω) : ℝ :=
  P.H (A ⊓ S) + P.H (B ⊓ S) - P.H (A ⊓ B ⊓ S) - P.H S

def Law.violation (P : Law Ω) (A B C D : Setoid Ω) : ℝ :=
  P.CMI A B ⊤ - P.CMI A B C - P.CMI A B D - P.CMI C D ⊤

/-- Summing the four oriented inequalities cancels all asymmetric terms. -/
theorem Law.ingleton (P : Law Ω) (A B C D : Setoid Ω) :
    7 * P.violation A B C D ≤ P.H (A ⊓ B ⊓ C ⊓ D) := by
  have h₁ := P.direction A B C D
  have h₂ := P.direction B A C D
  have h₃ := P.direction A B D C
  have h₄ := P.direction B A D C
  simp only [violation, CMI, inf_top_eq, P.H_top, inf_comm, inf_left_comm]
    at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]


namespace Joint
open Finset
variable {n k : ℕ}

/-- Agreement on the selected coordinates. -/
def obs (S : Finset (Fin n)) : Setoid (Fin n → Fin k) where
  r x y := ∀ i ∈ S, y i = x i
  iseqv := ⟨fun _ _ _ => rfl,fun e i hi => (e i hi).symm,
    fun e f i hi => (f i hi).trans (e i hi)⟩

theorem obs_zero : (obs ∅ : Setoid (Fin n → Fin k)) = ⊤ := by
  apply Setoid.ext
  intro x y
  exact ⟨fun _ => trivial,fun _ _ hi => False.elim (notMem_empty _ hi)⟩

theorem obs_union (S T : Finset (Fin n)) :
    (obs (S ∪ T) : Setoid (Fin n → Fin k)) = obs S ⊓ obs T := by
  apply Setoid.ext
  intro x y
  change (∀ i ∈ S ∪ T, y i = x i) ↔ (∀ i ∈ S, y i = x i) ∧ ∀ i ∈ T, y i = x i
  simp only [mem_union]
  grind

def H (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ x : Fin n → Fin k, -(p x *
    Real.log (∑ y ∈ univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))

theorem H_eq (P : Law (Fin n → Fin k)) (S : Finset (Fin n)) :
    H P.wt S = P.H (obs S) := by
  simp only [H, Law.H, Law.mass, Law.avg, sum_filter,sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  congr 2
  apply sum_congr rfl
  intro y _
  by_cases e : ∀ i ∈ S, y i = x i
  · exact (ite_eq_left e).trans (ite_eq_left (show obs S x y from e)).symm
  · exact (ite_eq_right e).trans (ite_eq_right (show ¬obs S x y from e)).symm

def info (p : (Fin n → Fin k) → ℝ) (X Y Z : Finset (Fin n)) : ℝ :=
  H p (X ∪ Z) + H p (Y ∪ Z) - H p (X ∪ Y ∪ Z) - H p Z

theorem info_eq (P : Law (Fin n → Fin k)) (X Y Z : Finset (Fin n)) :
    info P.wt X Y Z = P.CMI (obs X) (obs Y) (obs Z) := by
  simp only [info, H_eq, obs_union, Law.CMI]

theorem seventh (p : (Fin 4 → Fin k) → ℝ)
    (hp : (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) :
    7 * (info p {0} {1} ∅ - info p {0} {1} {2} - info p {0} {1} {3} -
      info p {2} {3} ∅) ≤ H p univ := by
  let P : Law (Fin 4 → Fin k) := ⟨p,hp.1,hp.2⟩
  change 7 * (info P.wt {0} {1} ∅ - info P.wt {0} {1} {2} -
    info P.wt {0} {1} {3} - info P.wt {2} {3} ∅) ≤ H P.wt univ
  have e : (univ : Finset (Fin 4)) = {0} ∪ {1} ∪ {2} ∪ {3} := by decide
  simp only [e,info_eq,H_eq,obs_union,obs_zero]
  exact P.ingleton (obs {0}) (obs {1}) (obs {2}) (obs {3})

end Joint

end
end SeventhInfo

theorem Conjectures.InfoInequalities.IngletonBelowSeventh : (by
  classical
  exact
    let H : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Finset (Fin n) → ℝ :=
      fun n k p S => ∑ x : Fin n → Fin k,
        -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))
    let Dist : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Prop :=
      fun n k p => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    let I : (k : ℕ) → ((Fin 4 → Fin k) → ℝ) → Finset (Fin 4) → Finset (Fin 4) → Finset (Fin 4) → ℝ :=
      fun k p X Y Z => H 4 k p (X ∪ Z) + H 4 k p (Y ∪ Z) - H 4 k p (X ∪ Y ∪ Z) - H 4 k p Z
    let V : (k : ℕ) → ((Fin 4 → Fin k) → ℝ) → ℝ :=
      fun k p => I k p {0} {1} ∅ - I k p {0} {1} {2} - I k p {0} {1} {3} - I k p {2} {3} ∅
    ∀ (k : ℕ) (p : (Fin 4 → Fin k) → ℝ), Dist 4 k p → 7 * V k p ≤ H 4 k p Finset.univ) := by
  intro H Dist I V k p hp
  exact SeventhInfo.Joint.seventh p hp
