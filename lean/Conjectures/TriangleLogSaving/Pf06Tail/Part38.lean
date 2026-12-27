import Conjectures.TriangleLogSaving.Pf06Tail.Part37
import Main
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

theorem threshold :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ k : ℕ,
      (2:ℝ)^k * (L X * F X^2) ≤ b*size X → Full X k :=
  threshold_of_grh LFunction_eq_zero_re

theorem fixed_level :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ k ≤ level b X, Full X k := by
  obtain ⟨b,p,v⟩ := threshold
  refine ⟨b,p,?_⟩
  filter_upwards [v,fits_level p] with X i g
  exact fun k l => i k (g k l)

theorem fixed_lower (p : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ k ≤ cols X (-1-ε), Full X k := by
  obtain ⟨b,_,v⟩ := fixed_level
  filter_upwards [v,within_level (b := b) p] with X i g
  exact fun k l => i k (l.trans g)

theorem after_deleting :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℕ in atTop, ∀ δ : ℝ,
      Full X (cols X (1-δ) - shortfall b δ X) := by
  obtain ⟨b,p,v⟩ := fixed_level
  refine ⟨b,p,?_⟩
  filter_upwards [v] with X i
  exact fun δ => i _ (Nat.sub_le_iff_le_add.mpr (level_distance b δ X))

end Broad

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

open OAI.Ostmann

def soft : Signs := fun j n => if Odd n then realJacobi (primeCol j) n else 0

theorem soft_box (j n : ℕ) : |soft j n| ≤ 1 := by
  unfold soft
  split
  · exact realJacobi_abs_le _ _
  norm_num

theorem soft_signal (o : Odd n) (U : Finset ℕ) :
    signal soft U n = realJacobi (atom U) n := by
  unfold signal soft realJacobi atom
  induction U using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | @insert j U h ih =>
    rw [prod_insert h,prod_insert h,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul,ih,ite_eq_left o]

theorem soft_even (o : ¬Odd n) (u : U.Nonempty) : signal soft U n = 0 := by
  obtain ⟨i,p⟩ := u
  exact prod_eq_zero p (by simp [soft,o])

theorem soft_positive (T : Finset ℕ) (n m : ℕ) :
    0 ≤ ∑ U ∈ T.powerset, signal soft U n * signal soft U m := by
  simp only [signal,← prod_mul_distrib,← prod_one_add]
  refine prod_nonneg fun j _ => ?_
  have h := mul_le_mul (soft_box j n) (soft_box j m) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at h
  linarith only [(abs_le.mp h).1]

theorem preserve_nonprincipal {ψ : DirichletCharacter ℝ q} (p : ψ ≠ 1) :
    ψ.ringHomComp Complex.ofRealHom ≠ 1 := by
  intro e
  apply p
  refine MulChar.ext' fun a => Complex.ofReal_injective ?_
  change ψ.ringHomComp Complex.ofRealHom a =
    (1 : DirichletCharacter ℝ q).ringHomComp Complex.ofRealHom a
  rw [e,MulChar.ringHomComp_one]

theorem soft_character (u : U.Nonempty) :
    ∃ χ : DirichletCharacter ℂ (8*atom U), χ ≠ 1 ∧
      ∀ n : ℕ, χ (n : ZMod (8*atom U)) = (signal soft U n : ℂ) := by
  obtain ⟨ψ,p,f⟩ := exists_nonsquare_jacobi_character (atom U) (atom_pos U) (atom_non_square u)
  refine ⟨ψ.ringHomComp Complex.ofRealHom,preserve_nonprincipal p,fun n => ?_⟩
  change ((ψ (n:ZMod (8*atom U)):ℝ):ℂ) = _
  rw [f]
  split
  · rw [soft_signal (by assumption)]
  · rw [soft_even (by assumption) u]

end Broad

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

open Goldbach GoldbachSmoothing ArithmeticFunction

def boxRange (X : ℕ) := range (2*(2*X)+1)

def boxWeight (X n : ℕ) : ℝ :=
  vonMangoldt n * rise (4*span (2*X)) (span (2*X)) n

def boxCoeff (X : ℕ) (U : Finset ℕ) :=
  coefficient soft (boxRange X) (boxWeight X) U

theorem Ready.half (r : Ready X) : 0 < span (2*X) :=
  (by norm_num : (0:ℝ) < 7).trans_le (span_high (by have := r.big;omega))

theorem Ready.weights (r : Ready X) (n : ℕ) : 0 ≤ boxWeight X n :=
  mul_nonneg vonMangoldt_nonneg (rise_box r.half _ _).1

theorem box_sub (X : ℕ) : primes X ⊆ boxRange X := by
  intro n i
  have e := (mem_Ioc.mp (mem_filter.mp i).1).2
  exact mem_range.mpr (by omega)

theorem Ready.covers (r : Ready X) (p : n ∈ primes X) : L X ≤ boxWeight X n := by
  obtain ⟨l,h⟩ := mem_Ioc.mp (mem_filter.mp p).1
  have v : (n:ℝ) ≤ 4 * span (2*X) := by rw [span_eq];exact_mod_cast h
  rw [boxWeight,vonMangoldt_apply_prime (mem_filter.mp p).2,rise_one r.half v,mul_one]
  exact Real.log_le_log (by have : 0 < X := by linarith [r.big]
                            positivity) (Nat.cast_le.mpr l.le)

theorem Ready.transform (r : Ready X) {χ : DirichletCharacter ℂ q}
    (e : ∀ n : ℕ, χ (n : ZMod q) = (signal soft U n : ℂ)) :
    takeAll χ (2*X) 4 = (boxCoeff X U : ℂ) := by
  rw [takeAll_eq χ (by norm_num : (4:ℝ) ≤ 7) (by have := r.big;omega),boxCoeff,
    coefficient,Complex.ofReal_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [twistedCoefficient,Pi.mul_apply,e,rise_complex,boxWeight]
  push_cast
  ring

theorem Ready.trivial (r : Ready X) :
    takeAll (1 : DirichletCharacter ℂ 1) (2*X) 4 = (boxCoeff X ∅ : ℂ) := by
  refine r.transform fun n => ?_
  rw [show (n:ZMod 1) = 1 from Subsingleton.elim _ _,map_one]
  simp [signal]

end Broad

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

open Goldbach GoldbachSmoothing

def Envelope (C : ℝ) (X : ℕ) := ∀ k ≤ cols X 2, ∀ U ∈ (range k).powerset,
  |boxCoeff X U - (if U = ∅ then 9*(X:ℝ)/4 else 0)| ≤ cost C X

theorem Ready.main (r : Ready X) :
    kernel (4*span (2*X)) (span (2*X)) 1 = ((9*(X:ℝ)/4:ℝ):ℂ) := by
  rw [kernel_one _ r.half]
  congr 1
  unfold span
  push_cast
  ring

theorem Ready.model (r : Ready X) (l : k ≤ cols X 2) (z : U ∈ (range k).powerset) :
    ∃ q : ℕ, 0 < q ∧ conductorFactor q ≤ 40*(L X*F X) ∧
      ∃ χ : DirichletCharacter ℂ q, takeAll χ (2*X) 4 = (boxCoeff X U : ℂ) ∧
        principalFlag χ * kernel (4*span (2*X)) (span (2*X)) 1 =
          ((if U = ∅ then 9*(X:ℝ)/4 else 0:ℝ):ℂ) := by
  rcases U.eq_empty_or_nonempty with e|u
  · subst U
    refine ⟨1,by omega,?_,1,r.trivial,?_⟩
    · rw [Nat.cast_one,conductorFactor,log_one]
      linarith only [one_le_mul_of_one_le_of_one_le r.l r.f]
    simp [principalFlag,r.main]
  have v := atom_pos U
  obtain ⟨χ,y,e⟩ := soft_character u
  refine ⟨8*atom U,by positivity,?_,χ,r.transform e,?_⟩
  · push_cast
    exact r.budget l z
  simp [principalFlag,y,u.ne_empty]

theorem envelope : ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, Ready X → Envelope C X := by
  obtain ⟨D,p,y⟩ := wide LFunction_eq_zero_re
  refine ⟨40*D,by positivity,?_⟩
  intro X r k l U z
  obtain ⟨q,i,v,χ,e,d⟩ := r.model l z
  have : NeZero q := ⟨i.ne'⟩
  have t := y q χ 4 (span (2*X)) le_rfl (by norm_num) (span_high (by have := r.big;omega))
  change ‖takeAll χ (2*X) 4 - _‖ ≤ _ at t
  rw [e,d,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at t
  have m : span (2*X) ≤ X := by
    unfold span
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) X]
  have n := conductor_pos (show (1:ℝ) ≤ q by exact_mod_cast i)
  exact t.trans ((mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt m) p.le)
    v n.le (by positivity)).trans_eq (by unfold cost;ring))

end Broad

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

def shadow (T A : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ U ∈ T.powerset, (coefficient soft A w U)^2

theorem shadow_eq (T A : Finset ℕ) (w : ℕ → ℝ) :
    shadow T A w =
      ∑ n ∈ A, ∑ m ∈ A, w n * w m * ∑ U ∈ T.powerset, signal soft U n * signal soft U m := by
  simpa only [shadow,one_mul] using spectral_identity soft T A w (fun _ => 1)

theorem shadow_le {w' : ℕ → ℝ} (T : Finset ℕ) (s : P ⊆ Q)
    (p : ∀ n ∈ P, 0 ≤ w n) (q : ∀ n ∈ Q, 0 ≤ w' n) (e : ∀ n ∈ P, w n ≤ w' n) :
    shadow T P w ≤ shadow T Q w' := by
  rw [shadow_eq,shadow_eq]
  have v (n : ℕ) (i : n ∈ Q) (m : ℕ) (j : m ∈ Q) :
      0 ≤ w' n * w' m * ∑ U ∈ T.powerset, signal soft U n * signal soft U m :=
    mul_nonneg (mul_nonneg (q _ i) (q _ j)) (soft_positive _ _ _)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg s (fun n i _ => sum_nonneg (v n i)))
  refine sum_le_sum fun n i => ?_
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg s (fun m j _ => v n (s i) m j))
  exact sum_le_sum fun m j => mul_le_mul_of_nonneg_right
    (mul_le_mul (e n i) (e m j) (p m j) (q n (s i))) (soft_positive _ _ _)

theorem Ready.row_signal (r : Ready X) (p : n ∈ primes X) (U : Finset ℕ) :
    signal soft U n = (jacobiSym (maskValue U) n:ℝ) := by
  have y : Odd n := (mem_filter.mp p).2.odd_of_ne_two
    (by have := (mem_Ioc.mp (mem_filter.mp p).1).1;have := r.big;omega)
  rw [soft_signal y]
  simp only [OAI.Ostmann.realJacobi,atom,Nat.cast_prod,maskValue]

theorem Ready.constant (r : Ready X) (U : Finset ℕ) :
    coefficient soft (primes X) (fun _ => L X) U =
      L X * (∑ n ∈ primes X, jacobiSym (maskValue U) n : ℤ) := by
  rw [coefficient,Int.cast_sum,mul_sum]
  exact sum_congr rfl fun n p => by rw [r.row_signal p]

end Broad

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

def collisions (X k : ℕ) : ℝ :=
  edges (row primeTable k) (primes X) (primes X)

theorem Ready.exact (r : Ready X) (l : k ≤ cols X 2) :
    shadow (range k) (primes X) (fun _ => L X) =
      L X^2 * (2^k * collisions X k) := by
  have o : Valid X k := fun j m => r.valid j (m.trans_le l)
  have h := congrArg (Int.cast (R := ℝ))
    (edges_jacobi o (Subset.rfl : primes X ⊆ primes X) (Subset.rfl : primes X ⊆ primes X))
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast] at h
  unfold shadow collisions
  rw [← h,mul_sum]
  exact sum_congr rfl fun U _ => by rw [r.constant,Int.cast_sum]; ring

theorem Ready.lower (r : Ready X) (l : k ≤ cols X 2) :
    L X^2 * (2^k * collisions X k) ≤ shadow (range k) (boxRange X) (boxWeight X) := by
  rw [← r.exact l]
  exact shadow_le _ (box_sub X) (fun _ _ => r.lp.le) (fun n _ => r.weights n) (fun _ => r.covers)

theorem Envelope.square (y : Envelope C X) (l : k ≤ cols X 2) (z : U ∈ (range k).powerset) :
    boxCoeff X U ^ 2 ≤
      (if U = ∅ then 11*(X:ℝ)^2 else 0) + 2*cost C X ^ 2 := by
  have v := sq_le_sq.mpr ((y k l U z).trans (le_abs_self _))
  by_cases e : U = ∅
  · rw [ite_eq_left e] at v ⊢
    nlinarith only [v,sq_nonneg (boxCoeff X U - 9*(X:ℝ)/2),sq_nonneg (X:ℝ)]
  rw [ite_eq_right e,sub_zero] at v
  rw [ite_eq_right e]
  linarith only [v,sq_nonneg (cost C X)]

theorem Envelope.upper (y : Envelope C X) (l : k ≤ cols X 2) :
    shadow (range k) (boxRange X) (boxWeight X) ≤
      11*(X:ℝ)^2 + 2^k * (2*cost C X^2) := by
  unfold shadow
  apply le_trans (sum_le_sum fun U z => y.square l z)
  simp [sum_add_distrib,card_powerset]

end Broad

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Broad

variable {X k m n i q : ℕ} {T P Q R S U : Finset ℕ} {w : ℕ → ℝ}
variable {a h t c v b C D ε δ : ℝ}

def uniform (A : ℝ) (X k : ℕ) :=
  (2:ℝ)^k * collisions X k ≤ 704*(size X:ℝ)^2 +
    A*2^k*size X*(L X*F X^2)

theorem Envelope.normalize (y : Envelope C X) (r : Ready X)
    (m : (X:ℝ) ≤ 8*size X*L X) (l : k ≤ cols X 2) :
    uniform (16*C^2) X k := by
  have z := (r.lower l).trans (y.upper l)
  have u : 0 < L X := r.lp
  have t : cost C X ^ 2 = C^2 * X * (L X*F X)^2 := by
    rw [cost,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [t] at z
  unfold uniform
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos u)
  apply z.trans
  calc
    _ ≤ 11*(8*size X*L X)^2 + 2^k * (2*(C^2 * (8*size X*L X) * (L X*F X)^2)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) m 2)
        (by norm_num)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (sq_nonneg C))
            (sq_nonneg _)) (by norm_num)) (by positivity))
    _ = _ := by ring

theorem collision_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop, ∀ k ≤ cols X 2, uniform A X k := by
  obtain ⟨C,p,y⟩ := envelope
  refine ⟨16*C^2,by positivity,?_⟩
  filter_upwards [ready,eventually_size] with X r u
  exact fun _ l => (y X r).normalize r u.2.2.1 l

theorem uniform.start {A : ℝ} (e : uniform A X k) (p : 0 ≤ A)
    (y : fits b X k) :
    (2:ℝ)^k * collisions X k ≤ (704+A*b)*(size X:ℝ)^2 := by
  refine e.trans ?_
  have i := mul_le_mul_of_nonneg_left y
    (mul_nonneg p (Nat.cast_nonneg (α := ℝ) (size X)))
  linarith only [i]

def Seed (B : ℝ) (X k : ℕ) :=
  Full X k ∧ (2:ℝ)^k * collisions X k ≤ B * (size X:ℝ)^2

theorem seeds :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ k ≤ level b X, Seed B X k := by
  obtain ⟨b,p,y⟩ := threshold
  obtain ⟨A,i,j⟩ := collision_bound
  let c := min b 1
  have v : 0 < c := lt_min p zero_lt_one
  refine ⟨c,704+A*c,v,by positivity,?_⟩
  filter_upwards [fits_level v,ready,eventually_quota,y,j] with X m r q a z
  intro k l
  have u := m k l
  have g := u.length r (min_le_right _ _) (by omega)
  exact ⟨a k (u.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Nat.cast_nonneg _))),(z k g).start i.le u⟩

end Broad

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Flow

variable {X k m n i j r z : ℕ} {T P Q R S U : Finset ℕ} {g f : Table}
variable {a b c d p q x y t u h A B C D ε δ : ℝ}

def whole (a : ℝ) : Prop := a = 0 ∨ 1 ≤ a

def den (t a b : ℝ) := 1 + t * (a+b-2)

def wt (t a b : ℝ) := a*b / den t a b

def correction (t a b x y : ℝ) :=
  (x*y - t * (b*(x^2-a)+a*(y^2-b))) / den t a b ^ 2

def remnant (t d a b : ℝ) :=
  2 * wt (2*t) a b * (d - den (2*t) a b)^2 / d^2

theorem whole.pos (h : whole a) : 0 ≤ a := by rcases h with h|h <;> linarith

theorem whole.nat (n : ℕ) : whole n := by
  rcases Nat.eq_zero_or_pos n with e|e
  · exact Or.inl (by rw [e,Nat.cast_zero])
  exact Or.inr (by exact_mod_cast e)

theorem whole.add (h : whole a) (i : whole b) : whole (a+b) := by
  rcases h with h|h
  · rwa [h,zero_add]
  exact Or.inr (h.trans (le_add_of_nonneg_right i.pos))

theorem den_pos (u : 0 ≤ t) (p : 1 ≤ a) (q : 1 ≤ b) : 0 < den t a b := by
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg u (by linarith))

theorem wt_pos (u : 0 ≤ t) (p : whole a) (q : whole b) : 0 ≤ wt t a b := by
  rcases p with p|p
  · simp [wt,p]
  rcases q with q|q
  · simp [wt,q]
  exact div_nonneg (mul_nonneg (zero_le_one.trans p) (zero_le_one.trans q)) (den_pos u p q).le

theorem wt_cancel (u : 0 ≤ t) (p : whole a) (q : whole b) : wt t a b * den t a b = a*b := by
  rcases p with p|p
  · simp [wt,p]
  rcases q with q|q
  · simp [wt,q]
  exact div_mul_cancel₀ _ (den_pos u p q).ne'

theorem wt_bounds (p : whole a) (q : whole b) :
    wt 1 a b ≤ min a b ∧ min a b ≤ 2*wt 1 a b := by
  have pa := p.pos
  have pb := q.pos
  rcases p with p|p
  · simp [wt,p,min_eq_left pb]
  rcases q with q|q
  · simp [wt,q,min_eq_right pa]
  have h := den_pos zero_le_one p q
  rw [wt,div_le_iff₀ h,← mul_div_assoc,le_div_iff₀ h,den]
  rcases le_total a b with e|e
  · rw [min_eq_left e]
    constructor <;> nlinarith
  rw [min_eq_right e]
  constructor <;> nlinarith

theorem remnant_pos (u : 0 ≤ t) (p : whole a) (q : whole b) (d : ℝ) :
    0 ≤ remnant t d a b := by
  have := wt_pos (by positivity : 0 ≤ 2*t) p q
  unfold remnant
  positivity

end Flow

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Flow

variable {X k m n i j r z : ℕ} {T P Q R S U : Finset ℕ} {g f : Table}
variable {a b c d p q x y t u h A B C D ε δ : ℝ}

def child (v : Word j) (u : Bool) : Word (j+1) :=
  Fin.snoc (α := fun _ => Bool) v u

theorem child_sum (H : Word (j+1) → ℝ) :
    (∑ v, H v) = ∑ v : Word j, (H (child v false) + H (child v true)) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (n := j) (fun _ => Bool)) H,
    Fintype.sum_prod_type,Fintype.sum_bool,Finset.sum_add_distrib,add_comm]
  rfl

theorem child_iff (g : Table) (n : ℕ) (v : Word j) (u : Bool) :
    row g (j+1) n = child v u ↔ row g j n = v ∧ g n j = u := by
  constructor
  · intro e
    refine ⟨funext fun i => ?_,?_⟩
    · have h := congrFun e i.castSucc
      rw [child,Fin.snoc_castSucc] at h
      exact h
    have h := congrFun e (Fin.last j)
    rw [child,Fin.snoc_last] at h
    exact h
  rintro ⟨e,h⟩
  rw [← e,← h]
  exact (Fin.snoc_init_self (row g (j+1) n)).symm

def group (g : Table) (P : Finset ℕ) (v : Word j) :=
  P.filter fun n => row g j n = v

def amount (g : Table) (P : Finset ℕ) (v : Word j) : ℝ :=
  freq (row g j) P v

def signed (g : Table) (P : Finset ℕ) (v : Word j) :=
  ∑ n ∈ group g P v, (sgn (g n j) : ℝ)

theorem child_group (g : Table) (P : Finset ℕ) (v : Word j) (u : Bool) :
    group g P (child v u) = (group g P v).filter (fun n => g n j = u) := by
  ext n
  simp only [group,mem_filter,child_iff,and_assoc]

theorem amount_card (g : Table) (P : Finset ℕ) (v : Word j) :
    amount g P v = ((group g P v).card:ℝ) := rfl

theorem amount_pos (g : Table) (P : Finset ℕ) (v : Word j) :
    0 ≤ amount g P v := Nat.cast_nonneg _

theorem amount_split (g : Table) (P : Finset ℕ) (v : Word j) :
    amount g P v = amount g P (child v false) + amount g P (child v true) := by
  rw [amount_card,amount_card,amount_card,child_group,child_group,← Nat.cast_add]
  have h := card_filter_add_card_filter_not (s := group g P v) (fun n => g n j = false)
  simpa using (congrArg (Nat.cast (R := ℝ)) h.symm)

theorem signed_split (g : Table) (P : Finset ℕ) (v : Word j) :
    signed g P v = amount g P (child v false) - amount g P (child v true) := by
  rw [amount_card,amount_card,child_group,child_group]
  simp only [signed,← sum_boole (R := ℝ),← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by cases g n j <;> simp [sgn]

end Flow

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PrefixAndShift
noncomputable section

theorem orderedPairs (p m : ℝ) :
    2 * (p * (p - 1) + m * (m - 1)) =
      (p + m) * (p + m - 1) + ((p - m)^2 - (p + m)) := by ring

def load (a b t : ℝ) : ℝ := a * b / (1 + t * (a + b))

def signedError (a b x y t : ℝ) : ℝ :=
  (x * y - t * (b * (x^2 - a) + a * (y^2 - b))) / (1 + t * (a + b))^2

private theorem tangent {r d h : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hp : 0 < d + h) :
    r * (d - h) / (2 * d^2) ≤ r / (2 * (d + h)) := by
  field_simp
  nlinarith only [mul_nonneg hr (sq_nonneg h)]

theorem splitLoad {a b x y t : ℝ} (ht : 0 ≤ t) (hs : 2 ≤ a + b)
    (hxp : 0 ≤ a + x) (hxm : 0 ≤ a - x) (hyp : 0 ≤ b + y) (hym : 0 ≤ b - y) :
    load a b t / (1 + 2 * t) + signedError a b x y t ≤
      2 * (load ((a+x)/2) ((b+y)/2) (2*t) + load ((a-x)/2) ((b-y)/2) (2*t)) := by
  let d := 1 + t * (a + b)
  let u := t * (x + y)
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hp : 0 < d + u := by
    unfold d u
    linarith only [mul_nonneg ht (add_nonneg hxp hyp)]
  have hm : 0 < d + -u := by
    unfold d u
    linarith only [mul_nonneg ht (add_nonneg hxm hym)]
  have h₁ := tangent (mul_nonneg hxp hyp) hd hp
  have h₂ := tangent (mul_nonneg hxm hym) hd hm
  have he : 0 < 1 + 2*t := by positivity
  have hc : a*b/d / (1+2*t) ≤ a*b*(d-2*t)/d^2 := by
    field_simp
    unfold d
    nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg t))
      (sub_nonneg.mpr hs)]
  refine le_trans ?_ (le_trans (add_le_add h₁ h₂) (le_of_eq ?_))
  · refine le_trans (add_le_add_left hc (signedError a b x y t)) ?_
    apply le_of_eq
    unfold signedError
    change a*b*(d-2*t)/d^2 + _ / d^2 = _
    field_simp
    unfold d u
    ring
  · unfold load
    rw [show 1+2*t*((a+x)/2+(b+y)/2) = d+u by unfold d u; ring,
        show 1+2*t*((a-x)/2+(b-y)/2) = d + -u by unfold d u; ring]
    field_simp

theorem emptySide {a b x y t : ℝ} (h : (a = 0 ∧ x = 0) ∨ (b = 0 ∧ y = 0)) :
    load a b t / (1 + 2*t) + signedError a b x y t = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [load, signedError]

theorem shiftSupport (N : ℕ) :
    3 * (N / 310) + N / 3100 ≤ N / 100 := by omega

theorem frequencyBudget {ρ low tail : ℝ} (hr : 0 ≤ ρ) (hm : ρ ≤ 316/100)
    (hl : low ≤ 11/1000) (hu : tail ≤ (155/513)^6 * (401/100*ρ - ρ^2)) :
    ρ^2 + low + tail < 10 := by
  have hq : 401/100*ρ - ρ^2 ≤ (401/100:ℝ)^2/4 := by
    nlinarith only [sq_nonneg (ρ - 401/200)]
  have hf := hu.trans (mul_le_mul_of_nonneg_left hq (by norm_num))
  nlinarith only [hf, hl, mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 316/100 + ρ by positivity)]

end
end GoldbachResearchTail.PrefixAndShift

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Flow

variable {X k m n i j r z : ℕ} {T P Q R S U : Finset ℕ} {g f : Table}
variable {a b c d p q x y t u h A B C D ε δ : ℝ}

theorem expand (u : 0 ≤ t) (p : whole a) (q : whole b) (h : d ≠ 0) :
    2*wt (2*t) a b =
      2*(a*b)*(2*d-den (2*t) a b)/d^2 + remnant t d a b := by
  have v := wt_cancel (by positivity : 0 ≤ 2*t) p q
  rw [remnant,← add_div,eq_div_iff (pow_ne_zero 2 h),← v]
  ring

theorem algebra (t a b c d : ℝ) :
    2*(a*b)*(2*den t (a+c) (b+d)-den (2*t) a b) +
    2*(c*d)*(2*den t (a+c) (b+d)-den (2*t) c d) =
    (a+c)*(b+d)*den t (a+c) (b+d) +
    ((a-c)*(b-d) - t*((b+d)*((a-c)^2-(a+c))+(a+c)*((b-d)^2-(b+d)))) := by
  unfold den
  ring

theorem exact_split (u : 0 ≤ t) (ha : whole a) (hb : whole b) (hc : whole c) (hd : whole d) :
    2*(wt (2*t) a b + wt (2*t) c d) =
      wt t (a+c) (b+d) + correction t (a+c) (b+d) (a-c) (b-d) +
      (remnant t (den t (a+c) (b+d)) a b + remnant t (den t (a+c) (b+d)) c d) := by
  rcases ha.add hc with v|v
  · have e : a = 0 := by linarith only [ha.pos,hc.pos,v]
    have f : c = 0 := by linarith only [ha.pos,hc.pos,v]
    simp [e,f,remnant,wt,correction]
  rcases hb.add hd with w|w
  · have e : b = 0 := by linarith only [hb.pos,hd.pos,w]
    have f : d = 0 := by linarith only [hb.pos,hd.pos,w]
    simp [e,f,remnant,wt,correction]
  have g := (den_pos u v w).ne'
  rw [mul_add,expand u ha hb g,expand u hc hd g,add_add_add_comm,← add_div,algebra,add_div]
  have e : (a+c)*(b+d)*den t (a+c) (b+d) / den t (a+c) (b+d)^2 = wt t (a+c) (b+d) := by
    unfold wt
    field_simp
  rw [e]
  rfl

theorem amount_whole (g : Table) (P : Finset ℕ) (v : Word j) : whole (amount g P v) :=
  whole.nat _

end Flow

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Flow

variable {X k m n i j r z : ℕ} {T P Q R S U : Finset ℕ} {g f : Table}
variable {a b c d p q x y t u h A B C D ε δ : ℝ}

def pair (g : Table) (P : Finset ℕ) (j : ℕ) : ℝ :=
  off (row g j) P

def drift (g : Table) (P : Finset ℕ) (j : ℕ) :=
  ∑ v : Word j, (signed g P v ^ 2 - amount g P v)

theorem pair_pos (g : Table) (P : Finset ℕ) (j : ℕ) : 0 ≤ pair g P j :=
  Nat.cast_nonneg _

theorem pair_sum (g : Table) (P : Finset ℕ) (j : ℕ) :
    pair g P j = ∑ v : Word j, amount g P v * (amount g P v - 1) := by
  rw [pair,off,Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  unfold amount
  generalize freq (row g j) P v = i
  rcases Nat.eq_zero_or_pos i with e|e
  · simp [e]
  rw [Nat.cast_mul,Nat.cast_sub e,Nat.cast_one]

theorem pair_step (g : Table) (P : Finset ℕ) (j : ℕ) :
    2 * pair g P (j+1) = pair g P j + drift g P j := by
  rw [pair_sum,child_sum,mul_sum,pair_sum,drift,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [amount_split g P v,signed_split]
  exact PrefixAndShift.orderedPairs _ _

theorem signed_sq (g : Table) (P : Finset ℕ) (v : Word j) :
    signed g P v ^ 2 - amount g P v =
      ∑ n ∈ group g P v, ∑ m ∈ (group g P v).erase n,
        (sgn (g n j):ℝ) * sgn (g m j) := by
  rw [signed,sq,sum_mul_sum,amount_card,
    show ((group g P v).card : ℝ) = ∑ _ ∈ group g P v, (1:ℝ) by simp,← sum_sub_distrib]
  refine sum_congr rfl fun n h => ?_
  rw [sub_eq_iff_eq_add,← sum_erase_add _ _ h]
  congr 1
  cases g n j <;> norm_num [sgn]

theorem signed_cross (g : Table) (P Q : Finset ℕ) (v : Word j) :
    signed g P v * signed g Q v =
      ∑ n ∈ group g P v, ∑ m ∈ group g Q v, (sgn (g n j):ℝ) * sgn (g m j) := by
  exact sum_mul_sum _ _ _ _

theorem signed_jacobi (h : Valid X (j+1)) (p : n ∈ primes X) :
    (sgn (primeTable n j):ℝ) = (jacobiSym (primeCol j:ℤ) n:ℝ) := by
  rcases prime_sign p (show (primeCol j).Prime from Nat.prime_nth_prime _) (h j (by omega))
    with e|e <;> norm_num [primeTable,sgn,e]

end Flow

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Flow

variable {X k m n i j r z : ℕ} {T P Q R S U : Finset ℕ} {g f : Table}
variable {a b c d p q x y t u h A B C D ε δ : ℝ}

def mixed (g : Table) (P Q : Finset ℕ) (j : ℕ) (t : ℝ) :=
  ∑ v : Word j, wt t (amount g P v) (amount g Q v)

def shift (g : Table) (P Q : Finset ℕ) (j : ℕ) (t : ℝ) :=
  ∑ v : Word j, correction t (amount g P v) (amount g Q v) (signed g P v) (signed g Q v)

def plus (g : Table) (P Q : Finset ℕ) (v : Word j) (u : Bool) (t : ℝ) :=
  remnant t (den t (amount g P v) (amount g Q v)) (amount g P (child v u)) (amount g Q (child v u))

def bonus (g : Table) (P Q : Finset ℕ) (j : ℕ) (t : ℝ) :=
  ∑ v : Word j, (plus g P Q v false t + plus g P Q v true t)

theorem mixed_pos (g : Table) (P Q : Finset ℕ) (j : ℕ) (u : 0 ≤ t) :
    0 ≤ mixed g P Q j t :=
  sum_nonneg fun _ _ => wt_pos u (amount_whole _ _ _) (amount_whole _ _ _)

theorem bonus_pos (g : Table) (P Q : Finset ℕ) (j : ℕ) (u : 0 ≤ t) :
    0 ≤ bonus g P Q j t := by
  have h (v : Word j) (i : Bool) : 0 ≤ plus g P Q v i t :=
    remnant_pos u (amount_whole _ _ _) (amount_whole _ _ _) _
  exact sum_nonneg fun v _ => add_nonneg (h v _) (h v _)

theorem mixed_exact (g : Table) (P Q : Finset ℕ) (j : ℕ) (u : 0 ≤ t) :
    2 * mixed g P Q (j+1) (2*t) =
      mixed g P Q j t + shift g P Q j t + bonus g P Q j t := by
  rw [mixed,child_sum,mul_sum,mixed,shift,bonus,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold plus
  rw [amount_split g P v,amount_split g Q v,signed_split,signed_split]
  exact exact_split u (amount_whole _ _ _) (amount_whole _ _ _)
    (amount_whole _ _ _) (amount_whole _ _ _)

theorem mixed_step (g : Table) (P Q : Finset ℕ) (j : ℕ) (u : 0 ≤ t) :
    mixed g P Q j t + shift g P Q j t ≤ 2 * mixed g P Q (j+1) (2*t) :=
  (le_add_of_nonneg_right (bonus_pos g P Q j u)).trans_eq (mixed_exact g P Q j u).symm

theorem finish (g : Table) (P : Finset ℕ) (z j : ℕ) :
    mixed g (lo P z) (hi P z) j 1 ≤ cap (row g j) P z ∧
    (cap (row g j) P z:ℝ) ≤ 2 * mixed g (lo P z) (hi P z) j 1 := by
  rw [mixed,cap,Nat.cast_sum,mul_sum]
  simp only [Nat.cast_min]
  exact ⟨sum_le_sum fun _ _ => (wt_bounds (amount_whole _ _ _) (amount_whole _ _ _)).1,
    sum_le_sum fun _ _ => (wt_bounds (amount_whole _ _ _) (amount_whole _ _ _)).2⟩

end Flow

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Flow

variable {X k m n i j r z : ℕ} {T P Q R S U : Finset ℕ} {g f : Table}
variable {a b c d p q x y t u h A B C D ε δ : ℝ}

theorem min_price (p : whole a) (q : whole b) (h : 0 ≤ t) :
    min a b ^ 2 / (1+t*(a+b)) ≤ wt t a b := by
  have i := p.pos
  have j := q.pos
  rcases p with p|p
  · simp [wt,p,min_eq_left j]
  rcases q with q|q
  · simp [wt,q,min_eq_right i]
  have v : (min a b)^2 ≤ a*b := by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min i j) i
  refine (div_le_div_of_nonneg_right v (by positivity)).trans ?_
  exact div_le_div_of_nonneg_left (mul_nonneg i j) (den_pos h p q) (by unfold den;linarith)

theorem amount_all (g : Table) (P : Finset ℕ) (j : ℕ) :
    (∑ v : Word j, amount g P v) = P.card := by
  rw [← sum_freq (row g j) P,Nat.cast_sum]
  rfl

theorem price_all (g : Table) (P : Finset ℕ) (z j : ℕ) (t : ℝ) :
    (∑ v : Word j, (1+t*(amount g (lo P z) v + amount g (hi P z) v))) =
      2^j + t * P.card := by
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,amount_all,amount_all,← Nat.cast_add,split_card]
  simp [Word]

theorem starting_mass (g : Table) (P : Finset ℕ) (z j : ℕ) (h : 0 ≤ t) :
    (cap (row g j) P z : ℝ)^2 / (2^j + t * P.card) ≤ mixed g (lo P z) (hi P z) j t := by
  rw [cap,Nat.cast_sum,← price_all g P z j t]
  simp only [Nat.cast_min]
  refine (sq_sum_div_le_sum_sq_div univ _ (fun v _ => ?_)).trans ?_
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg h (add_nonneg (amount_pos _ _ _) (amount_pos _ _ _)))
  exact sum_le_sum fun v _ => min_price (amount_whole g (lo P z) v)
    (amount_whole g (hi P z) v) h

def ratio (k j : ℕ) := (2:ℝ)^j / 2^k

theorem ratio_pos (k j : ℕ) : 0 < ratio k j := by unfold ratio; positivity

theorem ratio_self (k : ℕ) : ratio k k = 1 := div_self (by positivity)

theorem ratio_step (k j : ℕ) : ratio k (j+1) = 2 * ratio k j := by
  rw [ratio,ratio,pow_succ];ring

theorem starting (g : Table) (P : Finset ℕ) (z r : ℕ)
    (n : (P.card:ℝ) ≤ 2^k) (l : P.card ≤ 128*cap (row g r) P z) :
    (P.card:ℝ)^2/32768 ≤ (2:ℝ)^r * mixed g (lo P z) (hi P z) r (ratio k r) := by
  have q := (ratio_pos k r).le
  have e := (mul_le_mul_of_nonneg_left n q)
  rw [ratio,div_mul_cancel₀ _ (by positivity)] at e
  have y : ratio k r * P.card ≤ (2:ℝ)^r := e
  have v : (P.card:ℝ) ≤ 128*(cap (row g r) P z:ℝ) := by exact_mod_cast l
  apply le_trans _ (mul_le_mul_of_nonneg_left (starting_mass g P z r q) (by positivity))
  have s := pow_le_pow_left₀ (show 0 ≤ (P.card:ℝ) by positivity) v 2
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ 2^r by positivity),
    mul_le_mul_of_nonneg_left y (sq_nonneg (P.card:ℝ))]

end Flow

end
end GoldbachResearchTail.PF06.Balance
