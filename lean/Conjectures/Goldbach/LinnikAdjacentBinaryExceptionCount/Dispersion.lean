import Mathlib

/- A finite correlation criterion for consecutive failures. -/
namespace AdjacentPair

open Finset

abbrev Circle (X : ℕ) := ZMod (4 * X + 1)

def primeTests (X : ℕ) : Finset (Circle X) :=
  univ.filter fun t => t.val ≤ X ∧ t.val.Prime

def window (X : ℕ) : Finset ℕ := (Ico X (2 * X)).filter Even

def bad (m : ℕ) : Prop := ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

noncomputable def misses (X : ℕ) : Finset ℕ := by
  classical
  exact (window X).filter fun m => bad m ∧ bad (m + 2)

variable {X : ℕ}

def offsets (X : ℕ) : Finset (Circle X) :=
  ((window X) ×ˢ (window X)).image fun t => (t.2 : Circle X) - t.1

noncomputable def pair (f : Circle X → ℝ) (x : Circle X) : ℝ := f x + f (x + 2)

noncomputable def corr (f : Circle X → ℝ) (d : Circle X) : ℝ :=
  ∑ x : Circle X, f x * f (x + d)

noncomputable def kernel (f : Circle X → ℝ) (d : Circle X) : ℝ :=
  2 * corr f d + corr f (d + 2) + corr f (d - 2)

theorem corr_pair (f : Circle X → ℝ) (d : Circle X) :
    corr (pair f) d = kernel f d := by
  have shift (e : Circle X) :
      (∑ x : Circle X, f (x + 2) * f (x + 2 + e)) = corr f e :=
    Equiv.sum_comp (Equiv.addRight 2) (fun x => f x * f (x + e))
  unfold kernel
  rw [← shift (d - 2), two_mul]
  conv_rhs => lhs; lhs; rhs; rw [← shift d]
  unfold corr pair
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [show x + 2 + (d - 2) = x + d by abel,
      show x + 2 + d = x + d + 2 by abel, add_assoc x d 2]
  ring

theorem gram (f : Circle X → ℝ) (m n : Circle X) :
    (∑ p : Circle X, pair f (m - p) * pair f (n - p)) = kernel f (n - m) := by
  rw [← corr_pair]
  unfold corr
  have h := Equiv.sum_comp (Equiv.subLeft m)
    (fun t : Circle X => pair f t * pair f (t + (n - m)))
  simpa only [Equiv.subLeft_apply, show ∀ p : Circle X, m - p + (n - m) = n - p
    from fun p => by abel] using h

theorem quadratic (f : Circle X → ℝ) (A : Finset ℕ) :
    (∑ p : Circle X, (∑ m ∈ A, pair f (m - p)) ^ 2) =
    ∑ m ∈ A, ∑ n ∈ A, kernel f ((n : Circle X) - m) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simpa only [mul_comm] using gram f m n

theorem miss_eq (m : ℕ) (hm : m ∈ misses X) (p : Circle X) (hp : p ∈ primeTests X)
    (f w : Circle X → ℝ) (heq : ∀ z : Circle X, ¬ z.val.Prime → f z = w z) :
    pair f (m - p) = pair w (m - p) := by
  classical
  obtain ⟨hmw, h0, h2⟩ := mem_filter.mp hm
  obtain ⟨hI, _⟩ := mem_filter.mp hmw
  obtain ⟨hl, hu⟩ := mem_Ico.mp hI
  obtain ⟨_, hpX, hpP⟩ := mem_filter.mp hp
  have hv (j : ℕ) (hj : j ≤ 2) (hh : bad (m + j)) :
      ¬ ((m : Circle X) - p + j).val.Prime := by
    have he : (m : Circle X) - p + j = ((m + j - p.val : ℕ) : Circle X) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val]
      abel
    rw [he, ZMod.val_natCast_of_lt (by omega)]
    exact fun h => hh ⟨p.val, m + j - p.val, hpP, h, by omega⟩
  have h0' : ¬ ((m : Circle X) - p).val.Prime := by simpa using hv 0 (by decide) h0
  have h2' : ¬ ((m : Circle X) - p + 2).val.Prime := by simpa using hv 2 le_rfl h2
  unfold pair
  rw [heq _ h0', heq _ h2']

theorem gram_lower (A : Finset ℕ) (hA : A ⊆ misses X) (f w : Circle X → ℝ)
    (heq : ∀ z : Circle X, ¬ z.val.Prime → f z = w z)
    (L : ℝ) (hL : 0 ≤ L)
    (floor : ∀ m ∈ window X, L ≤ ∑ p ∈ primeTests X, pair w (m - p)) :
    ((A.card : ℝ) * L) ^ 2 ≤
      ((primeTests X).card : ℝ) * ∑ m ∈ A, ∑ n ∈ A, kernel f ((n : Circle X) - m) := by
  classical
  let F := fun p : Circle X => ∑ m ∈ A, pair f (m - p)
  have lo : (A.card : ℝ) * L ≤ ∑ p ∈ primeTests X, F p := by
    unfold F
    rw [sum_comm]
    calc
      _ = ∑ _m ∈ A, L := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro m hm
        have hw : m ∈ window X := (mem_filter.mp (hA hm)).1
        exact (floor m hw).trans_eq (sum_congr rfl fun p hp =>
          (miss_eq m (hA hm) p hp f w heq).symm)
  rw [← quadratic]
  refine (pow_le_pow_left₀ (by positivity) lo 2).trans ?_
  refine (sq_sum_le_card_mul_sum_sq (s := primeTests X) (f := F)).trans ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun p _ _ => sq_nonneg (F p))) (by positivity)

theorem translate_inj (A : Finset ℕ) (hA : A ⊆ misses X) (m : ℕ) :
    Set.InjOn (fun n : ℕ => (n : Circle X) - m) ↑A := by
  classical
  have hlt (n : ℕ) (hn : n ∈ A) : n < 4 * X + 1 := by
    have hw : n ∈ window X := (mem_filter.mp (hA hn)).1
    have := (mem_Ico.mp (mem_filter.mp hw).1).2
    omega
  intro a ha b hb hab
  have hh : (a : Circle X) = b := sub_left_inj.mp hab
  have hv := congrArg ZMod.val hh
  rwa [ZMod.val_natCast_of_lt (hlt a ha), ZMod.val_natCast_of_lt (hlt b hb)] at hv

def TopBound (X k : ℕ) (f : Circle X → ℝ) (V L : ℝ) : Prop :=
  ∀ D ⊆ offsets X, D.card = k → 0 ∈ D →
    V * (∑ d ∈ D, kernel f d) < (k : ℝ) * L ^ 2

theorem finite_transfer (k : ℕ) (hk : 0 < k) (f : Circle X → ℝ) (V L : ℝ)
    (lower : ∀ A ⊆ misses X, ((A.card : ℝ) * L) ^ 2 ≤
      V * ∑ m ∈ A, ∑ n ∈ A, kernel f ((n : Circle X) - m))
    (upper : TopBound X k f V L) : (misses X).card < k := by
  classical
  by_contra! h
  obtain ⟨A, hA, rfl⟩ := exists_subset_card_eq h
  have row (m : ℕ) (hm : m ∈ A) :
      V * (∑ n ∈ A, kernel f ((n : Circle X) - m)) <
        (A.card : ℝ) * L ^ 2 := by
    let d := fun n : ℕ => (n : Circle X) - m
    have hinj : Set.InjOn d ↑A := translate_inj A hA m
    have sub : A.image d ⊆ offsets X := by
      intro v hv
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨(m, n), mem_product.mpr
        ⟨(mem_filter.mp (hA hm)).1, (mem_filter.mp (hA hn)).1⟩, rfl⟩
    have zero : 0 ∈ A.image d := mem_image.mpr ⟨m, hm, sub_self _⟩
    have uu := upper _ sub (card_image_iff.mpr hinj) zero
    rw [sum_image hinj] at uu
    exact uu
  have low := lower A hA
  have hi := sum_lt_sum_of_nonempty (card_pos.mp hk) row
  rw [← mul_sum, sum_const, nsmul_eq_mul] at hi
  rw [mul_pow, sq (A.card : ℝ), mul_assoc] at low
  exact (not_lt_of_ge low) hi

noncomputable def excess (f : Circle X → ℝ) (B : ℝ) : ℝ :=
  ∑ d ∈ offsets X, max (kernel f d - B) 0

theorem top_of_excess (k : ℕ) (f : Circle X → ℝ) (V B L : ℝ) (hV : 0 ≤ V)
    (h : V * ((k : ℝ) * B + excess f B) < (k : ℝ) * L ^ 2) :
    TopBound X k f V L := by
  intro D hD hc _
  apply lt_of_le_of_lt _ h
  apply mul_le_mul_of_nonneg_left _ hV
  calc
    _ ≤ ∑ d ∈ D, (B + max (kernel f d - B) 0) := by
      refine sum_le_sum fun d _ => ?_
      linarith [le_max_left (kernel f d - B) 0]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, hc]
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg hD
        (fun d _ _ => le_max_right _ _))

def Budget (X : ℕ) : Prop :=
  ∃ (k : ℕ) (f w : Circle X → ℝ) (L : ℝ), 0 < k ∧ (k - 1)^9 ≤ X ∧ 0 ≤ L ∧
    (∀ z : Circle X, ¬ z.val.Prime → f z = w z) ∧
    (∀ m ∈ window X, L ≤ ∑ p ∈ primeTests X, pair w (m - p)) ∧
    TopBound X k f (primeTests X).card L

theorem from_budget (h : Budget X) : (misses X).card ^ 9 ≤ X := by
  obtain ⟨k, f, w, L, hk, hpow, hL, heq, floor, upper⟩ := h
  have hl := finite_transfer k hk f _ L (fun A hA => gram_lower A hA f w heq L hL floor) upper
  exact (Nat.pow_le_pow_left (show (misses X).card ≤ k - 1 by omega) 9).trans hpow

def Target : Prop := by
  classical
  exact
    let bad := fun m : ℕ => ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p+q
    ∃ T : ℕ, ∀ X ≥ T,
      let A := (Finset.Ico X (2*X)).filter (fun m => Even m ∧ bad m ∧ bad (m+2))
      A.card ^ 9 ≤ X

theorem close_target (h : ∃ T : ℕ, ∀ X ≥ T, (misses X).card ^ 9 ≤ X) : Target := by
  classical
  obtain ⟨T, hT⟩ := h
  refine ⟨T, fun X hX => ?_⟩
  have hv := hT X hX
  refine le_trans (Nat.pow_le_pow_left (card_le_card ?_) 9) hv
  intro m hm
  obtain ⟨hI, he, h0, h2⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hI, he⟩, h0, h2⟩

theorem transfer (h : ∃ T : ℕ, ∀ X ≥ T, Budget X) : Target := by
  obtain ⟨T, hT⟩ := h
  exact close_target ⟨T, fun X hX => from_budget (hT X hX)⟩

noncomputable def conv (f : Circle X → ℝ) (n : Circle X) : ℝ :=
  ∑ p : Circle X, f p * f (n - p)

def Gap (X : ℕ) (f : Circle X → ℝ) : Prop :=
  ∀ n ∈ Icc X (2 * X), Even n → bad n → conv f n ≤ -(X : ℝ) / 2

theorem gap_lower (f : Circle X → ℝ) (gap : Gap X f) (A : Finset ℕ)
    (hA : A ⊆ misses X) :
    ((A.card : ℝ) * (X : ℝ)) ^ 2 ≤
      (∑ p : Circle X, f p ^ 2) * ∑ m ∈ A, ∑ n ∈ A, kernel f ((n : Circle X) - m) := by
  classical
  let F := fun p : Circle X => ∑ m ∈ A, pair f (m - p)
  have hrow (m : ℕ) (hm : m ∈ A) :
      (∑ p : Circle X, f p * pair f (m - p)) ≤ -(X : ℝ) := by
    obtain ⟨hw, h0, h2⟩ := mem_filter.mp (hA hm)
    obtain ⟨hI, he⟩ := mem_filter.mp hw
    obtain ⟨hl, hu⟩ := mem_Ico.mp hI
    have hu2 : m + 2 ≤ 2 * X := by obtain ⟨t, ht⟩ := he; omega
    have he2 : Even (m + 2) := he.add (by decide)
    have u := gap m (mem_Icc.mpr ⟨hl, hu.le⟩) he h0
    have v := gap (m + 2) (mem_Icc.mpr ⟨by omega, hu2⟩) he2 h2
    have eq : (∑ p : Circle X, f p * pair f (m - p)) =
        conv f m + conv f ((m + 2 : ℕ) : Circle X) := by
      unfold conv pair
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      rw [Nat.cast_add, Nat.cast_ofNat, mul_add,
        show (m : Circle X) - p + 2 = m + 2 - p by abel]
    rw [eq]
    linarith only [u, v]
  have lo : (A.card : ℝ) * X ≤ -(∑ p : Circle X, f p * F p) := by
    unfold F
    simp only [mul_sum]
    rw [sum_comm]
    have ss := sum_le_card_nsmul A _ _ hrow
    rw [nsmul_eq_mul, mul_neg] at ss
    linarith only [ss]
  rw [← quadratic]
  have sqlo := pow_le_pow_left₀ (by positivity) lo 2
  rw [neg_sq] at sqlo
  exact sqlo.trans (sum_mul_sq_le_sq_mul_sq univ f F)

def SignedBudget (X : ℕ) : Prop :=
  ∃ (k : ℕ) (f : Circle X → ℝ), 0 < k ∧ (k - 1)^9 ≤ X ∧ Gap X f ∧
    TopBound X k f (∑ p : Circle X, f p ^ 2) X

theorem signed_transfer (h : ∃ T : ℕ, ∀ X ≥ T, SignedBudget X) : Target := by
  obtain ⟨T, hT⟩ := h
  refine close_target ⟨T, fun X hX => ?_⟩
  obtain ⟨k, f, hk, hpow, gap, upper⟩ := hT X hX
  have hl := finite_transfer k hk f _ X (gap_lower f gap) upper
  exact (Nat.pow_le_pow_left (show (misses X).card ≤ k - 1 by omega) 9).trans hpow

end AdjacentPair
