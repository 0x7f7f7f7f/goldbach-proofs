import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Chebyshev

namespace GoldbachResearchTail.PF06
open Finset Filter
noncomputable section

def primes (X : ℕ) := (Ioc X (2*X)).filter Nat.Prime
def size (X : ℕ) := (primes X).card
def quota (X : ℕ) := ⌊(size X : ℝ) / Real.log X⌋₊
def cols (X : ℕ) (t : ℝ) :=
  ⌊(Real.log (size X) + t * Real.log (Real.log X)) / Real.log 2⌋₊

theorem size_le (X : ℕ) : size X ≤ X := by
  unfold size primes
  have h := card_filter_le (Ioc X (2 * X)) Nat.Prime
  rw [Nat.card_Ioc] at h
  omega

theorem binom_bound (X : ℕ) (hx : 2 < X) :
    Nat.centralBinom X ≤ (2*X) ^ (Nat.sqrt (2*X) + size X) * 4 ^ (2*X/3) := by
  let T := (range (2*X/3+1)).filter Nat.Prime
  let f (p : ℕ) := p ^ (Nat.centralBinom X).factorization p
  have hp : 0 < 2*X := by omega
  have supp : T ∪ primes X ⊆ range (2*X+1) := by
    intro p h
    simp only [T, primes, mem_union, mem_filter, mem_Ioc, mem_range] at h ⊢
    omega
  have dis : Disjoint T (primes X) := by
    apply disjoint_left.mpr
    intro p h k
    have := mem_range.mp (mem_filter.mp h).1
    have := (mem_Ioc.mp (mem_filter.mp k).1).1
    omega
  have eq : (∏ p ∈ T ∪ primes X, f p) = Nat.centralBinom X := by
    refine (prod_subset (f := f) supp ?_).trans (Nat.prod_pow_factorization_centralBinom X)
    intro p h notin
    by_cases pp : Nat.Prime p
    · have lt := mem_range.mp h
      have hs : ¬ (p < 2*X/3+1 ∨ X < p ∧ p ≤ 2*X) := by
        simpa [T, primes, pp] using notin
      rw [show f p = p ^ (Nat.centralBinom X).factorization p from rfl,
        Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hx (by omega) (by omega),
        pow_zero]
    · simp [f,Nat.factorization_eq_zero_of_not_prime _ pp]
  have point (p : ℕ) : f p ≤ 2*X := Nat.pow_factorization_choose_le hp
  have small : (∏ p ∈ T, f p) ≤ (2*X)^Nat.sqrt (2*X) * 4^(2*X/3) := by
    calc
      _ ≤ ∏ p ∈ T, (if p ≤ Nat.sqrt (2*X) then 2*X else 1) * p := by
        refine prod_le_prod fun p h => ?_
        have pp := (mem_filter.mp h).2
        split
        · exact (point p).trans (Nat.le_mul_of_pos_right _ pp.pos)
        · rename_i h'
          rw [one_mul]
          have hf : (Nat.centralBinom X).factorization p ≤ 1 :=
            Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge h'))
          exact (Nat.pow_le_pow_right pp.pos hf).trans (pow_one p).le
      _ ≤ _ := by
        rw [prod_mul_distrib, ← prod_filter, prod_const]
        apply Nat.mul_le_mul _ (primorial_le_four_pow _)
        apply Nat.pow_le_pow_right hp
        have c : (T.filter fun p => p ≤ Nat.sqrt (2*X)) ⊆ Icc 1 (Nat.sqrt (2*X)) := by
          intro p h
          exact mem_Icc.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).2.pos,(mem_filter.mp h).2⟩
        simpa using card_le_card c
  have large : (∏ p ∈ primes X, f p) ≤ (2*X)^size X := by
    simpa only [prod_const,size] using prod_le_prod (s := primes X) (fun p _ => point p)
  rw [prod_union dis] at eq
  rw [← eq, pow_add, mul_right_comm]
  exact Nat.mul_le_mul small large

theorem binom_log (X : ℕ) (hX : 4 ≤ X) :
    (X : ℝ) * Real.log 4 <
      Real.log X + ((Nat.sqrt (2*X) : ℝ) + size X) * Real.log (2*(X : ℝ)) +
        ((2*X/3 : ℕ) : ℝ) * Real.log 4 := by
  have hb := (Nat.four_pow_lt_mul_centralBinom X hX).trans_le
    (Nat.mul_le_mul_left X (binom_bound X (by omega)))
  have hb' : (4 : ℝ)^X < X * ((2*(X : ℝ))^(Nat.sqrt (2*X) + size X) *
      (4 : ℝ)^(2*X/3 : ℕ)) := by exact_mod_cast hb
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h := Real.log_lt_log (by positivity) hb'
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow, Nat.cast_add, ← add_assoc] at h
  exact h

theorem log_small : ∀ᶠ x : ℝ in atTop, Real.log x ≤ Real.sqrt x / 100 := by
  filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).bound
    (by norm_num : (0 : ℝ) < 1/100), eventually_ge_atTop 1] with x h hx
  rw [← Real.sqrt_eq_rpow,Real.norm_of_nonneg (Real.log_nonneg hx),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h
  linarith

theorem size_log_lower {X : ℕ} (hx : 4 ≤ X)
    (hs : Real.log (2*(X : ℝ)) ≤ Real.sqrt (2*(X : ℝ))/100) :
    (X : ℝ) ≤ 4 * size X * Real.log (2*(X : ℝ)) := by
  have h := binom_log X hx
  have x : (4 : ℝ) ≤ X := by exact_mod_cast hx
  have p : 0 < (X : ℝ) := by linarith
  have s : (Nat.sqrt (2*X) : ℝ) ≤ Real.sqrt (2*(X : ℝ)) := by
    simpa using (Real.nat_sqrt_le_real_sqrt (a := 2*X))
  have f : ((2*X/3 : ℕ) : ℝ) ≤ 2*(X : ℝ)/3 := by
    simpa using (Nat.cast_div_le (m := 2*X) (n := 3) (α := ℝ))
  have l : 1 ≤ Real.log 4 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have u : 1 ≤ Real.sqrt (2*(X : ℝ)) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2*X by linarith)
  have m : (1 + (Nat.sqrt (2*X) : ℝ)) * Real.log (2*(X : ℝ)) ≤ 4*X/100 := by
    calc
      _ ≤ (2 * Real.sqrt (2*(X : ℝ))) * (Real.sqrt (2*(X : ℝ))/100) :=
        mul_le_mul (by linarith) hs (Real.log_nonneg (by linarith)) (by positivity)
      _ = _ := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2*X by positivity)]
  linarith [Real.log_le_log p (show (X : ℝ) ≤ 2*X by linarith),
    mul_le_mul_of_nonneg_right f (by linarith : 0 ≤ Real.log 4),
    mul_le_mul_of_nonneg_left l p.le]

theorem eventually_size : ∀ᶠ X : ℕ in atTop,
    16 ≤ X ∧ 2 ≤ Real.log X ∧ (X : ℝ) ≤ 8 * size X * Real.log X ∧
    10 * Real.log X ≤ size X := by
  have hn : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, (Real.tendsto_log_atTop.comp hn).eventually
    (eventually_ge_atTop 2), (hn.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    log_small, hn.eventually log_small] with X hX hL h₂ hs
  change 2 ≤ Real.log X at hL
  have p : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have h := size_log_lower (show 4 ≤ X by omega) h₂
  have l : Real.log (2*(X : ℝ)) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) p.ne']
    linarith [Real.log_two_lt_d9]
  have c : (X : ℝ) ≤ 8 * size X * Real.log X := by
    linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (size X))]
  refine ⟨hX,hL,c,?_⟩
  have sq : (Real.log X)^2 ≤ (X : ℝ)/10000 := by
    have l2 := pow_le_pow_left₀ (Real.log_natCast_nonneg X) hs 2
    nlinarith [Real.sq_sqrt p.le]
  apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.log X)
  nlinarith

theorem eventually_quota : ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ 2 * quota X ≤ size X := by
  filter_upwards [eventually_size] with X h
  obtain ⟨_,hl,_,hn⟩ := h
  have lp : 0 < Real.log X := by linarith
  have q : (quota X : ℝ) * Real.log X ≤ size X :=
    (le_div_iff₀ lp).mp (Nat.floor_le (by positivity))
  constructor
  · exact Nat.floor_pos.mpr ((le_div_iff₀ lp).mpr (by linarith))
  · have r : 2 * (quota X : ℝ) ≤ size X := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (quota X)]
    exact_mod_cast r

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset

variable {V : Type} [DecidableEq V]

def freq (g : ℕ → V) (R : Finset ℕ) (v : V) : ℕ :=
  (R.filter fun q => g q = v).card

theorem freq_mono (g : ℕ → V) {R S : Finset ℕ} (h : R ⊆ S) (v : V) :
    freq g R v ≤ freq g S v :=
  card_le_card (filter_subset_filter _ h)

theorem sum_freq [Fintype V] (g : ℕ → V) (R : Finset ℕ) :
    ∑ v, freq g R v = R.card := by
  exact (card_eq_sum_card_fiberwise (f := g) (s := R) (t := univ)
    (fun _ _ => mem_univ _)).symm

theorem freq_union (g : ℕ → V) {R S : Finset ℕ} (h : Disjoint R S) (v : V) :
    freq g (R ∪ S) v = freq g R v + freq g S v := by
  unfold freq
  rw [filter_union, card_union_of_disjoint
    (h.mono (filter_subset _ _) (filter_subset _ _))]

abbrev Table := ℕ → ℕ → Bool
abbrev Word (k : ℕ) := Fin k → Bool

def row (b : Table) (k q : ℕ) : Word k := fun j => b q j

def digit (b : Table) (q j : ℕ) : ℕ := if b q j then 1 else 0

def sgn (x : Bool) : ℤ := if x then -1 else 1

def walsh (x : ℕ → Bool) (u : Finset ℕ) : ℤ := ∏ j ∈ u, sgn (x j)

def reading (b : Table) (R u : Finset ℕ) : ℤ := ∑ q ∈ R, walsh (b q) u

def Agree (b : Table) (R S : Finset ℕ) (k : ℕ) : Prop :=
  ∀ u ∈ (range k).powerset, reading b R u = reading b S u

theorem walsh_parity (b : Table) (q : ℕ) (u : Finset ℕ) :
    walsh (b q) u = if (∑ j ∈ u, digit b q j) % 2 = 0 then (1 : ℤ) else -1 := by
  have e : walsh (b q) u = (-1 : ℤ) ^ (∑ j ∈ u, digit b q j) := by
    rw [walsh, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun j _ => by cases h : b q j <;> simp [sgn, digit, h]
  rw [e]
  simp only [← Nat.even_iff]
  split
  · exact Even.neg_one_pow ‹_›
  · exact (Nat.not_even_iff_odd.mp ‹_›).neg_one_pow

def extend {k : ℕ} (v : Word k) (j : ℕ) : Bool :=
  if h : j < k then v ⟨j,h⟩ else false

theorem walsh_ext {k : ℕ} (b : Table) (q : ℕ) (v : Word k)
    (h : row b k q = v) {u : Finset ℕ} (hu : u ∈ (range k).powerset) :
    walsh (b q) u = walsh (extend v) u := by
  subst v
  exact prod_congr rfl fun j hj => by
    simp [extend, mem_range.mp (mem_powerset.mp hu hj), row]

theorem walsh_kernel {k : ℕ} (b : Table) (q : ℕ) (v : Word k) :
    ∑ u ∈ (range k).powerset, walsh (b q) u * walsh (extend v) u =
      if row b k q = v then (2 : ℤ) ^ k else 0 := by
  simp only [walsh, ← prod_mul_distrib, ← prod_one_add]
  split
  · rename_i e
    subst v
    calc
      _ = ∏ _j ∈ range k, (2 : ℤ) := by
        refine prod_congr rfl fun j hj => ?_
        simp only [extend, dite_eq_left (mem_range.mp hj), row]
        cases b q j <;> decide
      _ = _ := by rw [prod_const, card_range]
  · rename_i e
    obtain ⟨j, hj⟩ := Function.ne_iff.mp e
    refine prod_eq_zero (mem_range.mpr j.isLt) ?_
    simp only [extend, dite_eq_left j.isLt, Fin.eta]
    change b q j ≠ v j at hj
    cases hx : b q j <;> cases hy : v j <;> simp_all [sgn]

theorem walsh_inverse {k : ℕ} (b : Table) (R : Finset ℕ) (v : Word k) :
    ∑ u ∈ (range k).powerset, reading b R u * walsh (extend v) u =
      (2 : ℤ) ^ k * freq (row b k) R v := by
  simp only [reading, sum_mul]
  rw [sum_comm]
  simp_rw [walsh_kernel]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

theorem reading_by_row {k : ℕ} (b : Table) (R : Finset ℕ) {u : Finset ℕ}
    (hu : u ∈ (range k).powerset) :
    reading b R u = ∑ v : Word k, (freq (row b k) R v : ℤ) * walsh (extend v) u := by
  rw [reading, ← sum_fiberwise R (row b k)]
  refine sum_congr rfl fun v _ => ?_
  rw [freq, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun q hq => walsh_ext b q v (mem_filter.mp hq).2 hu

theorem agree_iff (b : Table) (R S : Finset ℕ) (k : ℕ) :
    Agree b R S k ↔ ∀ v, freq (row b k) R v = freq (row b k) S v := by
  constructor
  · intro h v
    apply Int.natCast_inj.mp
    apply mul_left_cancel₀ (pow_ne_zero k (by decide : (2 : ℤ) ≠ 0))
    rw [← walsh_inverse, ← walsh_inverse]
    exact sum_congr rfl fun u hu => congrArg (· * _) (h u hu)
  · intro h u hu
    rw [reading_by_row b R hu, reading_by_row b S hu]
    simp only [h]

theorem agree_mono {b : Table} {R S : Finset ℕ} {a k : ℕ}
    (h : Agree b R S k) (le : a ≤ k) : Agree b R S a := by
  intro u hu
  exact h u (mem_powerset.mpr ((mem_powerset.mp hu).trans (range_mono le)))

end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset

variable {V : Type} [DecidableEq V] [Fintype V]

def lo (P : Finset ℕ) (z : ℕ) := P.filter fun q => q ≤ z
def hi (P : Finset ℕ) (z : ℕ) := P.filter fun q => ¬ q ≤ z

def cap (g : ℕ → V) (P : Finset ℕ) (z : ℕ) :=
  ∑ v, min (freq g (lo P z) v) (freq g (hi P z) v)

def limitAt (g : ℕ → V) (P : Finset ℕ) (m z : ℕ) :=
  min (min m (P.card - m)) (cap g P z)

theorem split_card (P : Finset ℕ) (z : ℕ) :
    (lo P z).card + (hi P z).card = P.card :=
  card_filter_add_card_filter_not _

omit [Fintype V] in
theorem split_freq (g : ℕ → V) (P : Finset ℕ) (z : ℕ) (v : V) :
    freq g (lo P z) v + freq g (hi P z) v = freq g P v := by
  have h : Disjoint (lo P z) (hi P z) :=
    disjoint_left.mpr fun _ ha hb => (mem_filter.mp hb).2 (mem_filter.mp ha).2
  rw [← freq_union g h]
  congr 1
  exact filter_union_filter_not_eq _ _

theorem select_freq (g : ℕ → V) (P : Finset ℕ) (d : V → ℕ)
    (h : ∀ v, d v ≤ freq g P v) :
    ∃ R ⊆ P, ∀ v, freq g R v = d v := by
  have h₁ : ∀ v, ∃ A ⊆ P.filter (fun q => g q = v), A.card = d v :=
    fun v => exists_subset_card_eq (h v)
  choose A sub size using h₁
  refine ⟨univ.biUnion A, ?_, fun v => ?_⟩
  · intro q hq
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp (sub i hi)).1
  · have eq : (univ.biUnion A).filter (fun q => g q = v) = A v := by
      ext q
      constructor
      · intro hq
        obtain ⟨hu,hv⟩ := mem_filter.mp hq
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
        have e : i = v := (mem_filter.mp (sub i hi)).2.symm.trans hv
        exact e ▸ hi
      · intro hq
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,mem_univ _,hq⟩,(mem_filter.mp (sub v hq)).2⟩
    rw [freq, eq, size]

theorem cut_upper (g : ℕ → V) {P R S : Finset ℕ} {m : ℕ} (z : ℕ)
    (hR : R ∈ P.powersetCard m) (hS : S ∈ P.powersetCard m)
    (eq : ∀ v, freq g R v = freq g S v) :
    (lo R z).card - (lo S z).card ≤ limitAt g P m z := by
  obtain ⟨r,rm⟩ := mem_powersetCard.mp hR
  obtain ⟨s,sm⟩ := mem_powersetCard.mp hS
  have rL : lo R z ⊆ lo P z := filter_subset_filter _ r
  have sH : hi S z ⊆ hi P z := filter_subset_filter _ s
  have h : (lo R z).card ≤ (lo S z).card + cap g P z := by
    rw [← sum_freq g (lo R z), ← sum_freq g (lo S z), cap, ← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have := freq_mono g rL v
    have := freq_mono g sH v
    have := split_freq g R z v
    have := split_freq g S z v
    have := eq v
    omega
  have := split_card R z
  have := split_card S z
  have := split_card P z
  have := card_le_card rL
  have := card_le_card sH
  unfold limitAt
  omega

theorem pair_at (g : ℕ → V) (P : Finset ℕ) {z d : ℕ} (hd : d ≤ cap g P z) :
    ∃ A ⊆ lo P z, ∃ B ⊆ hi P z, A.card = d ∧ B.card = d ∧
      ∀ v, freq g A v = freq g B v := by
  obtain ⟨A₀,hA₀,cA₀⟩ := select_freq g (lo P z)
    (fun v => min (freq g (lo P z) v) (freq g (hi P z) v)) (fun _ => min_le_left _ _)
  have cs : A₀.card = cap g P z := by
    rw [← sum_freq g A₀, cap]
    exact sum_congr rfl fun v _ => cA₀ v
  obtain ⟨A,hA,cA⟩ := exists_subset_card_eq (hd.trans cs.ge)
  obtain ⟨B,hB,cB⟩ := select_freq g (hi P z) (freq g A) fun v =>
    (freq_mono g hA v).trans ((cA₀ v).le.trans (min_le_right _ _))
  refine ⟨A,hA.trans hA₀,B,hB,cA,?_,fun v => (cB v).symm⟩
  rw [← sum_freq g B, ← cA, ← sum_freq g A]
  exact sum_congr rfl fun v _ => cB v

theorem cut_attain (g : ℕ → V) (P : Finset ℕ) {m z d : ℕ} (hm : m ≤ P.card)
    (hd : d ≤ limitAt g P m z) :
    ∃ R ∈ P.powersetCard m, ∃ S ∈ P.powersetCard m,
      (∀ v, freq g R v = freq g S v) ∧ (lo R z).card = (lo S z).card + d := by
  unfold limitAt at hd
  obtain ⟨A,hA,B,hB,ca,cb,eq⟩ := pair_at g P (le_trans hd (min_le_right _ _))
  have dis : Disjoint A B :=
    disjoint_left.mpr fun _ a b => (mem_filter.mp (hB b)).2 (mem_filter.mp (hA a)).2
  have aP : A ⊆ P := hA.trans (filter_subset _ _)
  have bP : B ⊆ P := hB.trans (filter_subset _ _)
  have room : m - d ≤ (P \ (A ∪ B)).card := by
    rw [card_sdiff_of_subset (union_subset aP bP), card_union_of_disjoint dis]
    omega
  obtain ⟨T,ht,ct⟩ := exists_subset_card_eq room
  have tP : T ⊆ P := ht.trans sdiff_subset
  have at' : Disjoint A T :=
    disjoint_left.mpr fun _ a t => (mem_sdiff.mp (ht t)).2 (mem_union_left _ a)
  have bt : Disjoint B T :=
    disjoint_left.mpr fun _ b t => (mem_sdiff.mp (ht t)).2 (mem_union_right _ b)
  refine ⟨A ∪ T,mem_powersetCard.mpr ⟨union_subset aP tP,?_⟩,
    B ∪ T,mem_powersetCard.mpr ⟨union_subset bP tP,?_⟩,?_,?_⟩
  · rw [card_union_of_disjoint at']
    omega
  · rw [card_union_of_disjoint bt]
    omega
  · intro v
    rw [freq_union g at', freq_union g bt, eq v]
  · have al : lo A z = A := filter_true_of_mem fun _ a => (mem_filter.mp (hA a)).2
    have bl : lo B z = ∅ := filter_eq_empty_iff.mpr fun _ b => (mem_filter.mp (hB b)).2
    have l : lo (A ∪ T) z = lo A z ∪ lo T z := filter_union _ _ _
    have r : lo (B ∪ T) z = lo B z ∪ lo T z := filter_union _ _ _
    rw [l, r, al, bl, empty_union, card_union_of_disjoint
      (show Disjoint A (lo T z) from at'.mono_right (filter_subset _ _)), ca, add_comm]

theorem cut_iff (b : Table) (P : Finset ℕ) {m : ℕ} (hm : m ≤ P.card) (k z d : ℕ) :
    (∃ R ∈ P.powersetCard m, ∃ S ∈ P.powersetCard m, Agree b R S k ∧
      (lo R z).card = (lo S z).card + d) ↔ d ≤ limitAt (row b k) P m z := by
  constructor
  · rintro ⟨R,hR,S,hS,h,e⟩
    have t := cut_upper (row b k) z hR hS ((agree_iff _ _ _ _).mp h)
    omega
  · intro hd
    obtain ⟨R,hR,S,hS,h,e⟩ := cut_attain _ _ hm hd
    exact ⟨R,hR,S,hS,(agree_iff _ _ _ _).mpr h,e⟩

end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset
noncomputable section

def count (R : Finset ℕ) (z : ℕ) : ℝ := (lo R z).card

def peak {V : Type} [DecidableEq V] [Fintype V]
    (g : ℕ → V) (P I : Finset ℕ) := I.sup (cap g P)

def maximumGap (b : Table) (P I : Finset ℕ) (m k : ℕ) :=
  min (min m (P.card - m)) (peak (row b k) P I)

theorem gap_le {b : Table} {P R S I : Finset ℕ} {m k z : ℕ}
    (hR : R ∈ P.powersetCard m) (hS : S ∈ P.powersetCard m)
    (h : Agree b R S k) (hz : z ∈ I) :
    |count R z - count S z| ≤ (maximumGap b P I m k : ℝ) := by
  have eq := (agree_iff b R S k).mp h
  have hl : limitAt (row b k) P m z ≤ maximumGap b P I m k :=
    min_le_min_left _ (le_sup (f := cap (row b k) P) hz)
  have rs : (lo R z).card ≤ maximumGap b P I m k + (lo S z).card :=
    Nat.sub_le_iff_le_add.mp ((cut_upper (row b k) z hR hS eq).trans hl)
  have sr : (lo S z).card ≤ maximumGap b P I m k + (lo R z).card :=
    Nat.sub_le_iff_le_add.mp ((cut_upper (row b k) z hS hR (fun v => (eq v).symm)).trans hl)
  rw [abs_sub_le_iff]
  unfold count
  exact ⟨sub_le_iff_le_add.mpr (by exact_mod_cast rs), sub_le_iff_le_add.mpr (by exact_mod_cast sr)⟩

theorem gap_reached (b : Table) (P I : Finset ℕ) {m k d : ℕ} (hm : m ≤ P.card)
    (hne : I.Nonempty) (hd : d ≤ maximumGap b P I m k) :
    ∃ R ∈ P.powersetCard m, ∃ S ∈ P.powersetCard m, Agree b R S k ∧
      ∃ z ∈ I, |count R z - count S z| = (d : ℝ) := by
  obtain ⟨z,hz,e⟩ := exists_mem_eq_sup I hne (cap (row b k) P)
  rw [maximumGap, peak, e] at hd
  obtain ⟨R,hR,S,hS,h,he⟩ := (cut_iff b P hm k z d).mpr hd
  refine ⟨R,hR,S,hS,h,z,hz,?_⟩
  rw [count,count,he,Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _)]

def gaps (b : Table) (P I : Finset ℕ) (m k : ℕ) : Set ℝ :=
  {t | ∃ R ∈ P.powersetCard m, ∃ S ∈ P.powersetCard m, Agree b R S k ∧
    ∃ z ∈ I, |count R z - count S z| = t}

theorem maximum_spec (b : Table) (P I : Finset ℕ) {m : ℕ} (k : ℕ)
    (hm : m ≤ P.card) (hne : I.Nonempty) :
    IsGreatest (gaps b P I m k) (maximumGap b P I m k : ℝ) := by
  refine ⟨gap_reached b P I hm hne le_rfl, ?_⟩
  rintro _ ⟨R,hR,S,hS,h,z,hz,rfl⟩
  exact gap_le hR hS h hz

theorem normalized_spec (b : Table) (P I : Finset ℕ) {m : ℕ} (k : ℕ)
    (hm : m ≤ P.card) (hne : I.Nonempty) :
    IsGreatest ((fun t : ℝ => t / m) '' gaps b P I m k)
      ((maximumGap b P I m k : ℝ) / m) := by
  have h := maximum_spec b P I k hm hne
  refine ⟨⟨_,h.1,rfl⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact div_le_div_of_nonneg_right (h.2 ht) (Nat.cast_nonneg _)

theorem maximum_antitone (b : Table) (P I : Finset ℕ) {m : ℕ} (hm : m ≤ P.card)
    (hne : I.Nonempty) : Antitone (maximumGap b P I m) := by
  intro j k hj
  obtain ⟨R,hR,S,hS,h,z,hz,e⟩ := (maximum_spec b P I k hm hne).1
  have l := gap_le hR hS (agree_mono h hj) hz
  rw [e] at l
  exact_mod_cast l

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset Filter
noncomputable section

def Target : Prop := (open scoped Classical in
let prime := Nat.nth Nat.Prime
let bit := fun q j : ℕ => if jacobiSym (prime j : ℤ) q = -1 then (1:ℕ) else 0
let F := fun (R u : Finset ℕ) => ∑ q ∈ R,
 if (∑ j ∈ u, bit q j) % 2 = 0 then (1:ℤ) else -1
let agree := fun (R S : Finset ℕ) (k : ℕ) =>
 ∀ u ∈ (Finset.range k).powerset, F R u = F S u
let count := fun (R : Finset ℕ) (z : ℕ) => ((R.filter fun q => q ≤ z).card:ℝ)
∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c : ℝ, 0 < c ∧
∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let L := Real.log X
let P := (Finset.Ioc X (2*X)).filter Nat.Prime
let n := P.card
let m := ⌊(n:ℝ)/L⌋₊
let A := P.powersetCard m
let K := fun t : ℝ => ⌊(Real.log n + t * Real.log L)/Real.log 2⌋₊
1 ≤ m ∧
 (∀ R ∈ A, ∀ S ∈ A, agree R S (K (1+δ)) →
    ∀ z ∈ Finset.Icc X (2*X), |count R z - count S z| < ε*m) ∧
 ∃ R ∈ A, ∃ S ∈ A, agree R S (K (1-δ)) ∧
    ∃ z ∈ Finset.Icc X (2*X), c*m ≤ |count R z - count S z|)

def primeCol (j : ℕ) := Nat.nth Nat.Prime j
def primeTable : Table := fun q j => decide (jacobiSym (primeCol j : ℤ) q = -1)

def rawBit (q j : ℕ) := if jacobiSym (primeCol j : ℤ) q = -1 then (1 : ℕ) else 0
def rawRead (R u : Finset ℕ) : ℤ := ∑ q ∈ R,
  if (∑ j ∈ u, rawBit q j) % 2 = 0 then (1 : ℤ) else -1
def rawAgree (R S : Finset ℕ) (k : ℕ) :=
  ∀ u ∈ (range k).powerset, rawRead R u = rawRead S u

theorem raw_eq (R u : Finset ℕ) : rawRead R u = reading primeTable R u := by
  have de (q j : ℕ) : digit primeTable q j = rawBit q j := by
    simp [digit,primeTable,rawBit]
  simp only [rawRead,reading,walsh_parity,de]

theorem raw_iff (R S : Finset ℕ) (k : ℕ) :
    rawAgree R S k ↔ Agree primeTable R S k := by
  simp only [rawAgree,Agree,raw_eq]

def cuts (X : ℕ) := Icc X (2*X)
def capacity (X k : ℕ) := peak (row primeTable k) (primes X) (cuts X)
def gap (X k : ℕ) := maximumGap primeTable (primes X) (cuts X) (quota X) k

theorem cuts_ne (X : ℕ) : (cuts X).Nonempty :=
  ⟨X,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩

theorem gap_eq {X : ℕ} (h : 2*quota X ≤ size X) (k : ℕ) :
    gap X k = min (quota X) (capacity X k) := by
  have h' : quota X ≤ (primes X).card - quota X := by unfold size at h; omega
  unfold gap maximumGap
  rw [min_eq_left h']
  rfl

def requirements (X : ℕ) (δ ε c : ℝ) : Prop :=
  1 ≤ quota X ∧
  (∀ R ∈ (primes X).powersetCard (quota X), ∀ S ∈ (primes X).powersetCard (quota X),
    rawAgree R S (cols X (1+δ)) → ∀ z ∈ cuts X, |count R z - count S z| < ε*quota X) ∧
  ∃ R ∈ (primes X).powersetCard (quota X), ∃ S ∈ (primes X).powersetCard (quota X),
    rawAgree R S (cols X (1-δ)) ∧ ∃ z ∈ cuts X, c*quota X ≤ |count R z - count S z|

theorem target_unfold : Target ↔
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c : ℝ, 0 < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, 16 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X → requirements X δ ε c := Iff.rfl

theorem requirements_iff {X : ℕ} {δ ε c : ℝ}
    (hp : 1 ≤ quota X) (hm : quota X ≤ size X) :
    requirements X δ ε c ↔
      (gap X (cols X (1+δ)) : ℝ) < ε * quota X ∧ c * quota X ≤ gap X (cols X (1-δ)) := by
  constructor
  · rintro ⟨_,upper,R,hR,S,hS,h,z,hz,lb⟩
    obtain ⟨A,hA,B,hB,he,w,hw,e⟩ :=
      (maximum_spec primeTable (primes X) (cuts X) (cols X (1+δ)) hm (cuts_ne X)).1
    have u := upper A hA B hB ((raw_iff _ _ _).mpr he) w hw
    rw [e] at u
    exact ⟨u,lb.trans (gap_le hR hS ((raw_iff _ _ _).mp h) hz)⟩
  · rintro ⟨u,l⟩
    refine ⟨hp,fun R hR S hS h z hz => ?_,?_⟩
    · exact lt_of_le_of_lt (gap_le hR hS ((raw_iff _ _ _).mp h) hz) u
    · obtain ⟨R,hR,S,hS,h,z,hz,e⟩ :=
        (maximum_spec primeTable (primes X) (cuts X) (cols X (1-δ)) hm (cuts_ne X)).1
      exact ⟨R,hR,S,hS,(raw_iff _ _ _).mpr h,z,hz,by rw [e]; exact l⟩

def Upper (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, (capacity X (cols X (1+δ)) : ℝ) < ε * quota X

def Lower (δ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * quota X ≤ (capacity X (cols X (1-δ)) : ℝ)

theorem target_iff : Target ↔ ∀ δ : ℝ, 0 < δ → δ < 1 → Upper δ ∧ Lower δ := by
  rw [target_unfold]
  constructor
  · intro h δ hδ hδ'
    obtain ⟨c,hc,e⟩ := h δ hδ hδ'
    constructor
    · intro ε hε
      obtain ⟨N,_,he⟩ := e (min ε 1) (lt_min hε zero_lt_one)
      filter_upwards [eventually_ge_atTop N, eventually_quota] with X hx hq
      have a := ((requirements_iff hq.1 (by omega)).mp (he X hx)).1
      rw [gap_eq hq.2,Nat.cast_min] at a
      have m := Nat.cast_nonneg (α := ℝ) (quota X)
      have bound := mul_le_mul_of_nonneg_right (min_le_right ε 1) m
      have lo := mul_le_mul_of_nonneg_right (min_le_left ε 1) m
      rw [one_mul] at bound
      exact lt_of_lt_of_le ((min_lt_iff.mp a).resolve_left (not_lt.mpr bound)) lo
    · refine ⟨c,hc,?_⟩
      obtain ⟨N,_,he⟩ := e 1 zero_lt_one
      filter_upwards [eventually_ge_atTop N, eventually_quota] with X hx hq
      have a := ((requirements_iff hq.1 (by omega)).mp (he X hx)).2
      rw [gap_eq hq.2,Nat.cast_min] at a
      exact a.trans (min_le_right _ _)
  · intro h δ hδ hδ'
    obtain ⟨u,c,hc,l⟩ := h δ hδ hδ'
    refine ⟨min c 1,lt_min hc zero_lt_one,fun ε hε => ?_⟩
    have both : ∀ᶠ X : ℕ in atTop, 16 ≤ X ∧ requirements X δ ε (min c 1) := by
      filter_upwards [eventually_ge_atTop 16, eventually_quota, u ε hε, l] with X hx hq a b
      refine ⟨hx,(requirements_iff hq.1 (by omega)).mpr ?_⟩
      rw [gap_eq hq.2,gap_eq hq.2,Nat.cast_min,Nat.cast_min]
      refine ⟨lt_of_le_of_lt (min_le_right _ _) a,le_min ?_ ?_⟩
      · exact (mul_le_mul_of_nonneg_right (min_le_right c 1)
          (Nat.cast_nonneg (quota X))).trans (one_mul _).le
      · exact (mul_le_mul_of_nonneg_right (min_le_left c 1)
          (Nat.cast_nonneg (quota X))).trans b
    obtain ⟨N,hN⟩ := eventually_atTop.mp both
    exact ⟨N,(hN N le_rfl).1,fun X hx => (hN X hx).2⟩

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset Filter
noncomputable section

def Valid (X k : ℕ) := ∀ j < k, primeCol j ≤ X

theorem eventually_valid : ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, t ≤ 2 → Valid X (cols X t) := by
  have hn : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_size,hn.eventually log_small] with X h hs
  obtain ⟨hx,hL,_,hsize⟩ := h
  have lx : 0 < Real.log X := by linarith
  have px : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have sq : (Real.log X)^2 ≤ (X : ℝ)/10000 := by
    have l2 := pow_le_pow_left₀ lx.le hs 2
    nlinarith [Real.sq_sqrt px.le]
  have pi : 6 * Real.log X ≤ X.primeCounting := by
    have base := (Chebyshev.psi_ge_of_seven_le (n := X) (by omega)).trans
      (Chebyshev.psi_le_primeCounting_mul_log X)
    apply le_of_mul_le_mul_right _ lx
    nlinarith [Real.log_two_gt_d9]
  intro t ht j hj
  have nl := Real.log_le_log (by linarith : 0 < (size X : ℝ))
    (Nat.cast_le (α := ℝ) |>.mpr (size_le X))
  have aux : cols X t ≤ X.primeCounting := by
    apply Nat.floor_le_of_le
    refine le_trans ((div_le_iff₀ (by linarith [Real.log_two_gt_d9] :
      0 < Real.log 2)).mpr ?_) pi
    have u := mul_le_mul_of_nonneg_right ht (Real.log_nonneg (show 1 ≤ Real.log X by linarith))
    nlinarith [Real.log_two_gt_d9, Real.log_le_sub_one_of_pos lx]
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (n := X+1) (p := Nat.Prime)
    (hj.trans_le aux))

theorem column_bounds {X : ℕ} (hl : 1 ≤ Real.log X) (hp : 1 ≤ size X)
    {t : ℝ} (ht : 0 ≤ t) :
    (2 : ℝ)^cols X t ≤ (size X : ℝ) * (Real.log X)^t ∧
    (size X : ℝ) * (Real.log X)^t < 2 * (2 : ℝ)^cols X t := by
  have n : (1 : ℝ) ≤ size X := by exact_mod_cast hp
  have m : 0 < (size X : ℝ) * (Real.log X)^t :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have non : 0 ≤ (Real.log (size X) + t * Real.log (Real.log X)) / Real.log 2 :=
    div_nonneg (add_nonneg (Real.log_nonneg n) (mul_nonneg ht (Real.log_nonneg hl))) l2.le
  have logeq : Real.log ((size X : ℝ) * (Real.log X)^t) =
      Real.log (size X) + t * Real.log (Real.log X) := by
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith)]
  constructor
  · apply (Real.log_le_log_iff (by positivity) m).mp
    rw [Real.log_pow,logeq]
    exact (le_div_iff₀ l2).mp (Nat.floor_le non)
  · apply (Real.log_lt_log_iff m (by positivity)).mp
    rw [logeq, Real.log_mul (by norm_num) (by positivity), Real.log_pow, add_comm (Real.log 2), ← add_one_mul]
    exact (div_lt_iff₀ l2).mp (Nat.lt_floor_add_one _)

theorem prime_sign {X q p : ℕ} (hq : q ∈ primes X) (pp : p.Prime) (hp : p ≤ X) :
    jacobiSym (p : ℤ) q = 1 ∨ jacobiSym (p : ℤ) q = -1 := by
  obtain ⟨mem,pr⟩ := mem_filter.mp hq
  have cp := (Nat.coprime_primes pp pr).mpr (ne_of_lt (hp.trans_lt (mem_Ioc.mp mem).1))
  apply jacobiSym.eq_one_or_neg_one
  rw [Int.gcd_natCast_natCast]
  exact cp

def passes (k a : ℕ) := ∀ j < k, jacobiSym (primeCol j : ℤ) a = 1

theorem bit_eq_iff {X q r j : ℕ} (hq : q ∈ primes X) (hr : r ∈ primes X)
    (hj : primeCol j ≤ X) :
    primeTable q j = primeTable r j ↔ jacobiSym (primeCol j : ℤ) (q*r) = 1 := by
  have pp : (primeCol j).Prime := Nat.prime_nth_prime _
  have pq := (mem_filter.mp hq).2
  have pr := (mem_filter.mp hr).2
  rw [jacobiSym.mul_right' _ pq.ne_zero pr.ne_zero]
  rcases prime_sign hq pp hj with h|h <;> rcases prime_sign hr pp hj with e|e <;>
    norm_num [primeTable,h,e]

theorem row_eq_iff {X q r k : ℕ} (ok : Valid X k)
    (hq : q ∈ primes X) (hr : r ∈ primes X) :
    row primeTable k q = row primeTable k r ↔ passes k (q*r) := by
  constructor
  · intro e j hj
    exact (bit_eq_iff hq hr (ok j hj)).mp (congrFun e ⟨j,hj⟩)
  · intro h
    funext j
    exact (bit_eq_iff hq hr (ok j j.isLt)).mpr (h j j.isLt)

def maskValue (u : Finset ℕ) : ℤ := ∏ j ∈ u, (primeCol j : ℤ)

theorem mask_eq {X q k : ℕ} (ok : Valid X k) (hq : q ∈ primes X)
    {u : Finset ℕ} (hu : u ∈ (range k).powerset) :
    walsh (primeTable q) u = jacobiSym (maskValue u) q := by
  induction u using Finset.induction_on with
  | empty => simp [walsh,maskValue,jacobiSym.one_left]
  | @insert j u hj ih =>
    have sub := mem_powerset.mp hu
    have v : primeCol j ≤ X := ok j (mem_range.mp (sub (mem_insert_self j u)))
    have hu' := mem_powerset.mpr ((subset_insert j u).trans sub)
    have a : sgn (primeTable q j) = jacobiSym (primeCol j : ℤ) q := by
      rcases prime_sign hq (show (primeCol j).Prime from Nat.prime_nth_prime _) v with h|h <;>
        norm_num [primeTable,sgn,h]
    rw [walsh, prod_insert hj,maskValue,prod_insert hj,jacobiSym.mul_left,a]
    exact congrArg (_ * ·) (ih hu')

theorem reading_eq {X k : ℕ} (ok : Valid X k) {R : Finset ℕ} (hr : R ⊆ primes X)
    {u : Finset ℕ} (hu : u ∈ (range k).powerset) :
    reading primeTable R u = ∑ q ∈ R, jacobiSym (maskValue u) q :=
  sum_congr rfl fun _ hq => mask_eq ok (hr hq) hu

end
end GoldbachResearchTail.PF06
