import Conjectures.TriangleLogSaving.Pf06Tail.Part49

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

theorem patch_size (d : Disjoint P Q) (p : 0 ≤ t) (u : P ⊆ T) (v : Q ⊆ T) :
    sizeOfLaw T (patch P Q t) = wt t P.card Q.card := by
  unfold sizeOfLaw
  simp_rw [patch_abs d p]
  rw [sum_add_distrib,sum_add_distrib,piece_total (apart d u v),
    piece_total (links_mono u),piece_total (links_mono v),
    links_size,links_size,card_product,Nat.cast_mul,crossRate,sameRate,sameRate,
    show den t Q.card P.card = den t P.card Q.card by unfold den; rw [add_comm (Q.card:ℝ)]]
  by_cases h : den t P.card Q.card = 0
  · simp [wt,h]
  unfold wt
  field_simp
  unfold den
  ring

theorem patch_vote {v : Word j} (d : Disjoint (group g P v) (group g Q v)) (q : reads g j n)
    (u : group g P v ⊆ T) (w : group g Q v ⊆ T) :
    vote T (patch (group g P v) (group g Q v) t) n =
      correction t (amount g P v) (amount g Q v) (signed g P v) (signed g Q v) := by
  unfold vote patch
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [piece_sum (apart d u w),piece_sum (links_mono u),piece_sum (links_mono w),
    q.across,q.same,q.same,crossRate,sameRate,sameRate,correction,← amount_card,← amount_card,
    show den t (amount g Q v) (amount g P v) = den t (amount g P v) (amount g Q v) by
      unfold den;rw [add_comm (amount g Q v)]]
  ring

def patchAt (g : Table) (P Q : Finset ℕ) (j : ℕ) (t : ℝ) : Word j → Law :=
  fun v => patch (group g P v) (group g Q v) t

theorem patch_sub (g : Table) (P Q : Finset ℕ) (j : ℕ) (t : ℝ) :
    supported g (patchAt g P Q j t) := by
  intro v e h
  have u : e.1 ∉ group g P v := fun i => h (mem_filter.mp i).2
  have w : e.1 ∉ group g Q v := fun i => h (mem_filter.mp i).2
  simp [patchAt,patch,piece,mem_links,u,w]

theorem separated (g : Table) (P : Finset ℕ) (z : ℕ) (v : Word j) :
    Disjoint (group g (lo P z) v) (group g (hi P z) v) :=
  (cut_disjoint P z).mono (filter_subset _ _) (filter_subset _ _)

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

def bottomLaw (g : Table) (P : Finset ℕ) (z j : ℕ) (t : ℝ) :=
  combine g (patchAt g (lo P z) (hi P z) j t)

theorem bottom_light (g : Table) (P : Finset ℕ) (z j : ℕ) (p : 0 ≤ t) (h : t ≤ 1/2) :
    light P (bottomLaw g P z j t) :=
  fun e _ => patch_light (separated g P z _) p h e

theorem bottom_size (g : Table) (P : Finset ℕ) (z j : ℕ) (p : 0 ≤ t) :
    sizeOfLaw P (bottomLaw g P z j t) = mixed g (lo P z) (hi P z) j t := by
  rw [bottomLaw,(patch_sub _ _ _ _ _).size,mixed]
  exact sum_congr rfl fun v _ => patch_size (separated g P z v) p
    ((filter_subset _ _).trans (filter_subset _ _)) ((filter_subset _ _).trans (filter_subset _ _))

theorem bottom_vote (P : Finset ℕ) (z : ℕ) (t : ℝ) (h : reads g j n) :
    vote P (bottomLaw g P z j t) n = Flow.shift g (lo P z) (hi P z) j t := by
  rw [bottomLaw,(patch_sub _ _ _ _ _).vote,Flow.shift]
  exact sum_congr rfl fun v _ => patch_vote (separated g P z v) h
    ((filter_subset _ _).trans (filter_subset _ _)) ((filter_subset _ _).trans (filter_subset _ _))

theorem bottom_prior (P : Finset ℕ) (z : ℕ) (t : ℝ) (h : row f j = row g j) :
    bottomLaw f P z j t = bottomLaw g P z j t := by
  unfold bottomLaw combine patchAt group
  rw [h]

theorem ratio_small (a : j < k) : ratio k j ≤ 1/2 := by
  have i := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show j+1 ≤ k from a)
  rw [pow_succ] at i
  rw [ratio,div_le_iff₀ (by positivity)]
  linarith only [i]

theorem ratio_half (k : ℕ) (j : ℕ) : 0 ≤ min (ratio k j) (1/2) ∧ min (ratio k j) (1/2) ≤ 1/2 :=
  ⟨le_min (ratio_pos k j).le (by norm_num), min_le_right _ _⟩

def accepts (g : Table) (P : Finset ℕ) (z k j : ℕ) (ε t : ℝ) :=
  (2 ≤ ε * pair g P j → |Flow.drift g P j| ≤ t * pair g P j) ∧
    (j < k → 2 ≤ ε * mixed g (lo P z) (hi P z) j (ratio k j) →
      |Flow.shift g (lo P z) (hi P z) j (ratio k j)| ≤
        t * mixed g (lo P z) (hi P z) j (ratio k j))

theorem accepts_of_fine {X : ℕ} {z k : ℕ} (r : row f j = row g j)
    (h : reads f j n) (a : fine X ε t (topLaw g (primes X) j) n)
    (b : fine X ε t (bottomLaw g (primes X) z j (min (ratio k j) (1/2))) n) :
    accepts f (primes X) z k j ε t := by
  rw [fine,← top_prior (primes X) r,top_vote (primes X) h,top_size] at a
  refine ⟨a,fun l => ?_⟩
  rw [fine,min_eq_left (ratio_small l),← bottom_prior _ _ _ r,bottom_vote _ _ _ h,
    bottom_size _ _ _ _ (ratio_pos _ _).le] at b
  exact b

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

def table (u : ℕ → ℕ) : Table := fun q j => decide (jacobiSym (u j:ℤ) q = -1)

theorem table_eq : table primeCol = primeTable := rfl

theorem table_reads (u : ℕ → ℕ) (j : ℕ) : reads (table u) j (u j) := by
  intro n
  by_cases y : jacobiSym (u j:ℤ) n = -1 <;> simp [table,sgn,columns,y]

theorem table_row {u v : ℕ → ℕ} (h : ∀ i < j, u i = v i) : row (table u) j = row (table v) j := by
  funext n i
  simp only [row,table,h i i.isLt]

theorem Room.valid (s : Room X Y ε) : Valid Y (cols X 2) := by
  have a := s.width
  have l : 0 < L Y := log_pos (by exact_mod_cast (show 1 < Y by omega))
  have b : (Y:ℝ) ≤ 6 * (Y.primeCounting:ℝ) * L Y := by
    have e := (Chebyshev.psi_ge_of_seven_le (n := Y) (by omega)).trans
      (Chebyshev.psi_le_primeCounting_mul_log Y)
    unfold L
    linarith only [e,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) Y),
      Nat.cast_nonneg (α := ℝ) Y]
  have c : (cols X 2:ℝ) ≤ Y.primeCounting := by
    apply le_of_mul_le_mul_right _ l
    linarith only [s.spare,b,mul_nonneg (Nat.cast_nonneg (α := ℝ) Y.primeCounting) l.le]
  exact valid_count (by exact_mod_cast c)

def suitable (X z k j : ℕ) (ε t : ℝ) (u : ℕ → ℕ) (n : ℕ) :=
  fine X ε t (topLaw (table u) (primes X) j) n ∧
    fine X ε t (bottomLaw (table u) (primes X) z j (min (ratio k j) (1/2))) n

theorem suitable.eq {u v : ℕ → ℕ} (h : ∀ i < j, u i = v i) :
    suitable X z k j ε t u = suitable X z k j ε t v := by
  unfold suitable
  rw [top_prior _ (table_row h),bottom_prior _ _ _ (table_row h)]

theorem suitable.ok {u : ℕ → ℕ} (h : suitable X z k j ε t u (u j)) :
    accepts (table u) (primes X) z k j ε t :=
  accepts_of_fine rfl (table_reads u j) h.1 h.2

theorem Room.select (s : Room X Y ε) (p : 0 < t) (a : 16*ε ≤ t^2)
    (l : j ≤ cols X 2) (z k : ℕ) (u : ℕ → ℕ) :
    ∃ n ∈ primes Y, n ∉ (range j).image u ∧ suitable X z k j ε t u n := by
  have d : ((range j).image u).card ≤ cols X 2 := card_image_le.trans (by rw [card_range];exact l)
  exact s.toSource.fresh p a (top_light _ _ _) (bottom_light _ _ _ _
    (ratio_half k j).1 (ratio_half k j).2) d s.spare

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

variable {u₀ v₀ : ℕ → ℕ} {d₀ : ℕ}

structure Path (X Y r z k d₀ : ℕ) (ε t : ℝ) (u : ℕ → ℕ) : Prop where
  fixed : ∀ i < r, u i = primeCol i
  distinct : ∀ i < d₀, ∀ h < i, u h ≠ u i
  location : ∀ i < d₀, u i = primeCol i ∨ u i ∈ primes Y
  passed : ∀ i ∈ Ico r d₀, suitable X z k i ε t u (u i)
  retain : ∀ i ∈ Ico r d₀, suitable X z k i ε t u (primeCol i) → u i = primeCol i

theorem original : Path X Y r z k r ε t primeCol := by
  refine ⟨fun _ _ => rfl,?_,fun _ _ => Or.inl rfl,?_,?_⟩
  · intro i _ h l
    have b : Function.Injective primeCol := Nat.nth_injective Nat.infinite_setOfPred_prime
    exact fun e => l.ne (b e)
  · simp
  simp

theorem Path.inj (m : Path X Y r z k d₀ ε t u₀) :
    Set.InjOn u₀ (↑(range d₀) : Set ℕ) := by
  intro a i b j h
  rcases lt_trichotomy a b with l|l|l
  · exact (m.distinct b (mem_range.mp j) a l h).elim
  · exact l
  exact (m.distinct a (mem_range.mp i) b l h.symm).elim

theorem Path.advance (m : Path X Y r z k d₀ ε t u₀) (l : r ≤ d₀)
    (prior : ∀ i < d₀, v₀ i = u₀ i)
    (q : ∀ i < d₀, u₀ i ≠ v₀ d₀) (b : v₀ d₀ = primeCol d₀ ∨ v₀ d₀ ∈ primes Y)
    (e : suitable X z k d₀ ε t u₀ (v₀ d₀))
    (o : suitable X z k d₀ ε t u₀ (primeCol d₀) → v₀ d₀ = primeCol d₀) :
    Path X Y r z k (d₀+1) ε t v₀ := by
  have same (i : ℕ) (a : i ≤ d₀) : suitable X z k i ε t v₀ = suitable X z k i ε t u₀ :=
    suitable.eq fun h w => prior h (w.trans_le a)
  refine ⟨fun i a => (prior i (a.trans_le l)).trans (m.fixed i a),?_,?_,?_,?_⟩
  · intro i a h w
    rw [prior h (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with j|rfl
    · rw [prior i j]
      exact m.distinct i j h w
    exact q h w
  · intro i a
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with j|rfl
    · rw [prior i j]
      exact m.location i j
    exact b
  · intro i a
    obtain ⟨y,w⟩ := mem_Ico.mp a
    rw [same i (by omega)]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ w) with j|rfl
    · rw [prior i j]
      exact m.passed i (mem_Ico.mpr ⟨y,j⟩)
    exact e
  intro i a
  obtain ⟨y,w⟩ := mem_Ico.mp a
  rw [same i (by omega)]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ w) with j|rfl
  · rw [prior i j]
    exact m.retain i (mem_Ico.mpr ⟨y,j⟩)
  exact o

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

variable {u₀ : ℕ → ℕ} {d₀ : ℕ}

theorem Path.add (m : Path X Y r z k d₀ ε t u₀) (l : r ≤ d₀)
    (n : ℕ) (q : ∀ i < d₀, u₀ i ≠ n) (b : n = primeCol d₀ ∨ n ∈ primes Y)
    (e : suitable X z k d₀ ε t u₀ n)
    (o : suitable X z k d₀ ε t u₀ (primeCol d₀) → n = primeCol d₀) :
    Path X Y r z k (d₀+1) ε t (Function.update u₀ d₀ n) := by
  apply m.advance l (fun i a => Function.update_of_ne a.ne _ _)
  all_goals simp only [Function.update_self]
  all_goals assumption

theorem Path.extend (m : Path X Y r z k d₀ ε t u₀) (l : r ≤ d₀)
    (s : Room X Y ε) (p : 0 < t) (a : 16*ε ≤ t^2) (h : d₀ < cols X 2) :
    ∃ v, Path X Y r z k (d₀+1) ε t v := by
  by_cases b : suitable X z k d₀ ε t u₀ (primeCol d₀)
  · refine ⟨_,m.add l (primeCol d₀) ?_ (Or.inl rfl) b (fun _ => rfl)⟩
    intro i y e
    rcases m.location i y with o|o
    · have f : Function.Injective primeCol := Nat.nth_injective Nat.infinite_setOfPred_prime
      exact y.ne (f (o.symm.trans e))
    have v := (mem_Ioc.mp (mem_filter.mp o).1).1
    exact (not_lt.mpr (s.valid _ h)) (v.trans_eq e)
  obtain ⟨n,i,j,w⟩ := s.select p a h.le z k u₀
  exact ⟨_,m.add l n (fun i u t => j (mem_image.mpr ⟨i,mem_range.mpr u,t⟩))
    (Or.inr i) w (fun v => (b v).elim)⟩

theorem Room.complete (s : Room X Y ε) (p : 0 < t) (a : 16*ε ≤ t^2)
    (z k : ℕ) (l : r ≤ d₀) (h : d₀ ≤ cols X 2) :
    ∃ v, Path X Y r z k d₀ ε t v := by
  induction d₀, l using Nat.le_induction with
  | base => exact ⟨_,original⟩
  | succ d l ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    exact v.extend l s p a h

theorem Path.accepts_all (m : Path X Y r z k d₀ ε t u₀) :
    ∀ j ∈ Ico r d₀, accepts (table u₀) (primes X) z k j ε t :=
  fun j i => (m.passed j i).ok

theorem Path.keeps (m : Path X Y r z k d₀ ε t u₀) : Keeps (table u₀) r := by
  intro n i l
  rw [table,m.fixed i l]
  rfl

theorem Path.valid_cols (m : Path X Y r z k d₀ ε t u₀) (s : Room X Y ε) (h : d₀ ≤ cols X 2) :
    ∀ i < d₀, (u₀ i).Prime ∧ u₀ i ≤ 2*Y := by
  intro i l
  rcases m.location i l with y|y
  · rw [y]
    exact ⟨Nat.prime_nth_prime _,(s.valid i (l.trans_le h)).trans (by omega)⟩
  exact ⟨(mem_filter.mp y).2,(mem_Ioc.mp (mem_filter.mp y).1).2⟩

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

def factor (t : ℝ) (r j : ℕ) := exp (2*t*((j:ℝ)-r))

theorem factor_pos (t : ℝ) (r j : ℕ) : 0 < factor t r j := exp_pos _

theorem factor_mono (p : 0 ≤ t) (h : i ≤ j) : factor t r i ≤ factor t r j :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (Nat.cast_le.mpr h) _) (by positivity))

theorem factor_self (t : ℝ) (r : ℕ) : factor t r r = 1 := by simp [factor]

theorem factor_step (t : ℝ) (r j : ℕ) :
    factor t r (j+1) = factor t r j * exp (2*t) := by
  rw [factor,factor,← exp_add,Nat.cast_add,Nat.cast_one]
  ring_nf

theorem factor_one (p : 0 ≤ t) (h : r ≤ j) : 1 ≤ factor t r j :=
  (factor_self t r).symm.trans_le (factor_mono p h)

theorem up (p : 0 ≤ t) : 1+t ≤ exp (2*t) := by
  linarith only [p,add_one_le_exp (2*t)]

theorem down (p : 0 ≤ t) (h : t ≤ 1/2) : 1 ≤ exp (2*t)*(1-t) := by
  have y := mul_le_mul_of_nonneg_right (add_one_le_exp (2*t)) (by linarith : 0 ≤ 1-t)
  nlinarith only [y,mul_le_mul_of_nonneg_left h p]

theorem accepts.high (a : accepts g P z k j ε t) (p : 0 ≤ t) (h : 2 ≤ ε * pair g P j) :
    2 * pair g P (j+1) ≤ exp (2*t) * pair g P j := by
  rw [pair_step]
  linarith only [(abs_le.mp (a.1 h)).2, mul_le_mul_of_nonneg_right (up p) (pair_pos g P j)]

def held (g : Table) (P : Finset ℕ) (z k j : ℕ) :=
  mixed g (lo P z) (hi P z) j (ratio k j)

theorem held_pos (g : Table) (P : Finset ℕ) (z k j : ℕ) :
    0 ≤ held g P z k j := mixed_pos _ _ _ _ (ratio_pos k j).le

theorem accepts.low (a : accepts g P z k j ε t) (p : 0 ≤ t) (h : t ≤ 1/2) (m : j < k)
    (v : 2 ≤ ε * held g P z k j) :
    held g P z k j ≤ exp (2*t) * (2 * held g P z k (j+1)) := by
  have y : (1-t) * held g P z k j ≤ 2 * held g P z k (j+1) := by
    unfold held
    rw [ratio_step]
    apply le_trans _ (mixed_step g (lo P z) (hi P z) j (ratio_pos k j).le)
    linarith only [(abs_le.mp (a.2 m v)).1]
  apply le_trans _ (mul_le_mul_of_nonneg_left y (exp_pos _).le)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (held_pos _ _ _ _ _) (down p h)

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

theorem pair_chain (p : 0 ≤ t) (l : r ≤ m)
    (a : ∀ i ∈ Ico r m, accepts g P z k i ε t) (y : 0 ≤ ε)
    (v : 2 ≤ ε * pair g P m) :
    2^m * pair g P m ≤ 2^r * pair g P r * factor t r m := by
  induction m, l using Nat.le_induction with
  | base => rw [factor_self,mul_one]
  | succ i l ih =>
    have u : pair g P (i+1) ≤ pair g P i :=
      Nat.cast_le.mpr (off_anti g P (Nat.le_succ i))
    have x := v.trans (mul_le_mul_of_nonneg_left u y)
    have b := ih (fun j h => a j (mem_Ico.mpr
      ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2.trans (Nat.lt_succ_self _)⟩)) x
    have d := (a i (mem_Ico.mpr ⟨l,Nat.lt_succ_self i⟩)).high p x
    rw [factor_step,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left d (show (0:ℝ) ≤ 2^i by positivity),
      mul_le_mul_of_nonneg_right b (exp_pos (2*t)).le]

theorem held_chain (p : 0 ≤ t) (u : t ≤ 1/2) (l : r ≤ m) (q : m ≤ k)
    (a : ∀ i ∈ Ico r m, accepts g P z k i ε t) (y : 0 ≤ ε)
    (s : N ≤ 2^r * held g P z k r) (v : 2 * (2:ℝ)^m * factor t r m ≤ ε * N) :
    N ≤ 2^m * held g P z k m * factor t r m := by
  induction m, l using Nat.le_induction with
  | base => rwa [factor_self,mul_one]
  | succ i l ih =>
    have h : 2 * (2:ℝ)^i * factor t r i ≤ ε * N := by
      apply le_trans _ v
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (Nat.le_succ _)) (by norm_num)) (factor_mono p (Nat.le_succ _))
          (factor_pos _ _ _).le (by positivity)
    have b := ih (by omega) (fun j w => a j (mem_Ico.mpr
      ⟨(mem_Ico.mp w).1,(mem_Ico.mp w).2.trans (Nat.lt_succ_self _)⟩)) h
    have w : 2 ≤ ε * held g P z k i := by
      apply le_of_mul_le_mul_right _ (mul_pos (by positivity : (0:ℝ) < 2^i) (factor_pos t r i))
      linarith only [h,mul_le_mul_of_nonneg_left b y]
    have d := (a i (mem_Ico.mpr ⟨l,Nat.lt_succ_self i⟩)).low p u q w
    rw [pow_succ,factor_step]
    apply b.trans
    linarith only [mul_le_mul_of_nonneg_left d
      (mul_pos (by positivity : (0:ℝ) < 2^i) (factor_pos t r i)).le]

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

def Fuel (X r : ℕ) (δ ε t : ℝ) :=
  factor t r (cols X (1+δ)) ≤ gain δ X ∧
  2 * (2:ℝ)^cols X (1+δ) * gain δ X ≤ ε * ((size X:ℝ)^2/32768)

def Stable (X r : ℕ) (δ ε t : ℝ) (g : Table) :=
  ∀ j ∈ Ico r (cols X (1+δ)),
    accepts g (primes X) (middle X) (cols X (1-δ)) j ε t

theorem Stable.high (a : Stable X r δ ε t g) (s : Start X r δ B)
    (u : Fuel X r δ ε t) (p : 0 < ε) (y : 0 ≤ t) (v : 0 ≤ B)
    (o : Keeps g r) : High g X δ (B+1) := by
  let j := cols X (1+δ)
  let P := primes X
  have i := (s.2.2.2.2 g o).1
  have w := s.1.gp
  change (2:ℝ)^j * pair g P j ≤ _
  by_cases h : 2 ≤ ε * pair g P j
  · have c := pair_chain y (s.2.2.1.trans s.2.2.2.1) a p.le h
    apply c.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left u.1 (by positivity : 0 ≤ (B+1)*(size X:ℝ)^2))
    exact mul_le_mul_of_nonneg_right
      (by linarith only [i,sq_nonneg (size X:ℝ)]) (factor_pos _ _ _).le
  have m : 2 * (2:ℝ)^j * gain δ X ≤ ε * ((size X:ℝ)^2/32768) := u.2
  have f : (2:ℝ)^j * pair g P j ≤ (size X:ℝ)^2/32768 := by
    apply le_of_mul_le_mul_left _ p
    linarith only [m,mul_le_mul_of_nonneg_left (le_of_not_ge h)
      (show (0:ℝ) ≤ 2^j by positivity),mul_le_mul_of_nonneg_left s.1.pos
        (show (0:ℝ) ≤ 2^j by positivity)]
  exact f.trans (le_trans (by linarith only [mul_nonneg v (sq_nonneg (size X:ℝ)),sq_nonneg (size X:ℝ)] :
    (size X:ℝ)^2/32768 ≤ (B+1)*(size X:ℝ)^2) (le_mul_of_one_le_right (by positivity) s.1.pos))

theorem Stable.low (a : Stable X r δ ε t g) (s : Start X r δ B) (u : Fuel X r δ ε t)
    (p : 0 < ε) (y : 0 ≤ t) (h : t ≤ 1/2) (o : Keeps g r) : Low g X δ := by
  have l := s.2.2.2.1
  let k := cols X (1-δ)
  have c : factor t r k ≤ gain δ X := (factor_mono y l).trans u.1
  have w : 2 * (2:ℝ)^k * factor t r k ≤ ε * ((size X:ℝ)^2/32768) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) l)
      (by norm_num)) c (factor_pos _ _ _).le (by positivity)).trans u.2
  have q := held_chain (g := g) (P := primes X) (z := middle X) (k := k) y h
    s.2.2.1 le_rfl (fun i e => a i (mem_Ico.mpr
      ⟨(mem_Ico.mp e).1,(mem_Ico.mp e).2.trans_le l⟩)) p.le (Flow.first s o) w
  unfold held at q
  rw [ratio_self] at q
  exact q.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (finish _ _ _ _).1 (by positivity)) c (factor_pos _ _ _).le (by positivity))

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

def tolerance (δ : ℝ) := δ/64

def precision (δ : ℝ) := (tolerance δ)^2/16

theorem tol_pos (p : 0 < δ) : 0 < tolerance δ := by unfold tolerance;positivity

theorem tol_small (q : δ < 1) : tolerance δ ≤ 1/2 := by unfold tolerance;linarith

theorem prec_pos (p : 0 < δ) : 0 < precision δ := by
  unfold precision
  have := tol_pos p
  positivity

theorem prec_le (p : 0 < δ) (q : δ < 1) : precision δ ≤ 1 := by
  unfold precision
  nlinarith [tol_small q,tol_pos p]

theorem prec_exact (δ : ℝ) : 16*precision δ ≤ tolerance δ ^ 2 := by
  unfold precision; linarith

theorem length (b : ℝ) : ∀ᶠ X : ℕ in atTop,
    (cols X 2:ℝ) - Broad.level b X ≤ 16*F X := by
  filter_upwards [F_top.eventually (eventually_ge_atTop 1),
    F_top.eventually (eventually_ge_atTop (-log b)),n_scale] with X f z u
  have h : 0 < log 2 := by linarith only [log_two_gt_d9]
  have v : 0 ≤ log (size X) := log_nonneg (by exact_mod_cast u.2.2)
  have i : (cols X 2:ℝ) ≤ (log (size X) + 2*F X)/log 2 :=
    Nat.floor_le (a := (log (size X) + 2*F X)/log 2) (div_nonneg (by linarith) h.le)
  have j : (log (size X)-F X-2*log (F X)+log b)/log 2 < (Broad.level b X:ℝ)+1 :=
    Nat.lt_floor_add_one _
  apply le_of_mul_le_mul_right _ h
  linarith only [(div_lt_iff₀ h).mp j,(le_div_iff₀ h).mp i,
    log_le_sub_one_of_pos (zero_lt_one.trans_le f),z,f,log_two_lt_d9,
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (zero_le_one.trans f)]

theorem factor_le (p : 0 < δ) (q : δ < 1) (f : 0 ≤ F X) (l : 0 < L X)
    (i : (cols X 2:ℝ) - r ≤ 16*F X) :
    factor (tolerance δ) r (cols X (1+δ)) ≤ gain δ X := by
  have a : (cols X (1+δ):ℝ) ≤ cols X 2 := Nat.cast_le.mpr
    (columns_mono f (by linarith))
  have m : (cols X (1+δ):ℝ)-r ≤ 16*F X := by linarith
  rw [factor,gain,Real.rpow_def_of_pos l,show log (L X) = F X from rfl]
  exact exp_le_exp.mpr (by unfold tolerance;linarith only [mul_le_mul_of_nonneg_left m p.le])

theorem scale_low (p : 0 < ε) (q : δ < 1) (l : 1 ≤ L X) (n : 1 ≤ size X)
    (s : L X^4 ≤ size X) (v : 65536/ε ≤ L X) :
    2 * (2:ℝ)^cols X (1+δ) * gain δ X ≤ ε * ((size X:ℝ)^2/32768) := by
  have w := zero_lt_one.trans_le l
  have i := columns_mono (log_nonneg l : 0 ≤ F X) (show 1+δ ≤ 2 by linarith)
  have j := (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) i).trans
    (column_bounds l n (by norm_num : (0:ℝ) ≤ 2)).1
  rw [Real.rpow_two,show log (X:ℝ) = L X from rfl] at j
  have g : gain δ X ≤ L X := by
    rw [gain]
    exact (Real.rpow_le_rpow_of_exponent_le l (show δ/2 ≤ 1 by linarith)).trans_eq (rpow_one _)
  have a : 65536 * L X^3 ≤ ε*size X := by
    apply le_trans _ (mul_le_mul_of_nonneg_left s p.le)
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp v) (by positivity : 0 ≤ L X^3)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left j (by norm_num))
    g (by unfold gain;positivity) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) (size X))]

theorem funded (b : ℝ) (p : 0 < δ) (q : δ < 1) :
    ∀ᶠ X : ℕ in atTop, Fuel X (Broad.level b X) δ (precision δ) (tolerance δ) := by
  filter_upwards [length b,n_scale,L_top.eventually (eventually_ge_atTop (65536/precision δ))]
    with X d n v
  exact ⟨factor_le p q (log_nonneg n.1) (zero_lt_one.trans_le n.1) d,
    scale_low (prec_pos p) q n.1 n.2.2 n.2.1 v⟩

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

def passesAll (X r : ℕ) (δ : ℝ) (g : Table) :=
  Stable X r δ (precision δ) (tolerance δ) g

theorem passesAll.ends (p : 0 < δ) (q : δ < 1) (w : 0 ≤ B) (s : Start X r δ B)
    (u : Fuel X r δ (precision δ) (tolerance δ)) (o : Keeps g r) (a : passesAll X r δ g) :
    Endpoints g X δ (B+1) :=
  s.1.ends s.2.1 (by positivity)
    (Stable.high a s u (prec_pos p) (tol_pos p).le w o)
    (Stable.low a s u (prec_pos p) (tol_pos p).le (tol_small q) o)

theorem passesAll_reduce : ∃ b : ℝ, 0 < b ∧
    ((∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ X : ℕ in atTop,
      passesAll X (Broad.level b X) δ primeTable) → Target) := by
  obtain ⟨b,B,p,q,s⟩ := supply
  refine ⟨b,p,fun h => target_of_ends (B+1) ?_⟩
  intro δ v l
  filter_upwards [h δ v l,s δ v l,funded b v l] with X a m y
  exact passesAll.ends v l q.le m y (prime_keeps _) a

def modified (u : ℕ → ℕ) (d : ℕ) := (range d).filter fun i => u i ≠ primeCol i

theorem changes {u : ℕ → ℕ} (a : Path X Y r z k m ε t u) (l : m ≤ r+j) :
    (modified u m).card ≤ j := by
  have v : modified u m ⊆ Ico r (r+j) := by
    intro i y
    obtain ⟨b,c⟩ := mem_filter.mp y
    exact mem_Ico.mpr ⟨le_of_not_gt (fun h => c (a.fixed i h)),(mem_range.mp b).trans_le l⟩
  exact (card_le_card v).trans (by rw [Nat.card_Ico,Nat.add_sub_cancel_left])

structure Variant (X Y r : ℕ) (δ A : ℝ) (u : ℕ → ℕ) : Prop where
  admissible : Path X Y r (middle X) (cols X (1-δ)) (cols X (1+δ)) (precision δ) (tolerance δ) u
  prime : ∀ i < cols X (1+δ), (u i).Prime ∧ u i ≤ 2*Y
  small : 2*Y ≤ X
  result : Endpoints (table u) X δ A

theorem variant : ∃ b A : ℝ, 0 < b ∧ 0 < A ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ D : ℝ, 128 ≤ D ∧ ∀ᶠ X : ℕ in atTop,
      ∃ u : ℕ → ℕ, Variant X (edgeTop D X) (Broad.level b X) δ A u ∧
        (modified u (cols X (1+δ))).card ≤ shortfall b (-δ) X := by
  obtain ⟨b,B,v,l,s⟩ := supply
  refine ⟨b,B+1,v,by positivity,fun δ p q => ?_⟩
  obtain ⟨D,i,m⟩ := available (prec_pos p) (prec_le p q)
  refine ⟨D,i,?_⟩
  filter_upwards [m,s δ p q,funded b p q,F_top.eventually (eventually_ge_atTop 0)]
    with X y z h f
  have w := columns_mono f (show 1+δ ≤ 2 by linarith)
  obtain ⟨u,a⟩ := y.complete (tol_pos p) (prec_exact δ) (middle X) (cols X (1-δ))
    (z.2.2.1.trans z.2.2.2.1) w
  have e := passesAll.ends p q l.le z h a.keeps a.accepts_all
  have d := level_distance b (-δ) X
  rw [sub_neg_eq_add] at d
  exact ⟨u,⟨a,a.valid_cols y w,y.limit,e⟩,changes a d⟩

end Candidate

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Candidate

open Broad GoldbachResearchTail.PF06.Balance.Flow

variable {X Y k m n i j r z : ℕ} {T P Q R S U V : Finset ℕ} {g f : Table}
variable {a b c d x y t u h A B C D M N ε δ : ℝ} {e l : Edge}

def Both (g : Table) (X : ℕ) (δ A : ℝ) :=
  1 ≤ quota X ∧
  (∀ R ∈ (primes X).powersetCard (quota X), ∀ S ∈ (primes X).powersetCard (quota X),
    Agree g R S (cols X (1+δ)) →
    ∀ z ∈ cuts X, gain δ X * |count R z - count S z| ≤ A * quota X) ∧
  ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
    Agree g R S (cols X (1-δ)) ∧ |count R (middle X) - count S (middle X)| = quota X

theorem answers (a : Endpoints g X δ A) (w : Window X δ) (h : 2*quota X ≤ size X) :
    Both g X δ (2*A) := by
  refine ⟨w.m,?_,?_⟩
  · intro R i S j u z o
    exact (mul_le_mul_of_nonneg_left
      ((gap_le i j u o).trans (Nat.cast_le.mpr (min_le_right _ _))) w.gp.le).trans a.1
  have p : quota X ≤ (primes X).card := show quota X ≤ size X by omega
  have s : quota X ≤ (primes X).card - quota X := show quota X ≤ size X - quota X by omega
  obtain ⟨R,i,S,j,b,c⟩ := (cut_iff g (primes X) p (cols X (1-δ)) (middle X) (quota X)).mpr
    (le_min (le_min le_rfl s) a.2)
  refine ⟨R,i,S,j,b,?_⟩
  rw [count,count,c,Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]

theorem near :
    ∃ b A : ℝ, 0 < b ∧ 0 < A ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ D : ℝ, 128 ≤ D ∧ ∀ᶠ X : ℕ in atTop,
      ∃ u : ℕ → ℕ,
        (∀ i < Broad.level b X, u i = primeCol i) ∧
        Set.InjOn u (↑(range (cols X (1+δ))) : Set ℕ) ∧
        (∀ i < cols X (1+δ), (u i).Prime ∧ u i ≤ X ∧
          (u i = primeCol i ∨ u i ∈ primes (edgeTop D X))) ∧
        (modified u (cols X (1+δ))).card ≤ shortfall b (-δ) X ∧
        (modified u (cols X (1-δ))).card ≤ shortfall b δ X ∧
        Both (table u) X δ A := by
  obtain ⟨b,B,i,j,v⟩ := variant
  refine ⟨b,2*B,i,by positivity,fun δ p q => ?_⟩
  obtain ⟨D,a,y⟩ := v δ p q
  refine ⟨D,a,?_⟩
  filter_upwards [y,window p q,eventually_quota] with X e m t
  obtain ⟨u,h,w⟩ := e
  refine ⟨u,h.admissible.fixed,h.admissible.inj,fun i l =>
    ⟨(h.prime i l).1,(h.prime i l).2.trans h.small,h.admissible.location i l⟩,w,?_,
    answers h.result m t.2⟩
  have g : modified u (cols X (1-δ)) ⊆
      Ico (Broad.level b X) (Broad.level b X + shortfall b δ X) := by
    intro i s
    obtain ⟨f,c⟩ := mem_filter.mp s
    exact mem_Ico.mpr ⟨le_of_not_gt (fun l => c (h.admissible.fixed i l)),
      (mem_range.mp f).trans_le (level_distance b δ X)⟩
  exact (card_le_card g).trans (by rw [Nat.card_Ico,Nat.add_sub_cancel_left])

end Candidate

end
end GoldbachResearchTail.PF06.Balance
