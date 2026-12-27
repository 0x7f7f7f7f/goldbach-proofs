import Conjectures.TriangleLogSaving.Pf06Wide.Part23

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {T A B : Finset ℕ} {v : ℕ → ℝ} {r n H j : ℕ} {b C D : ℝ}

theorem walk_error (w : ∀ p ∈ T, v p ^ 2 = 1)
    (c : 0 ≤ C) (d : 0 ≤ D) (u : n ≤ H)
    (low : ∀ U, U ≠ ∅ → U.card ≤ j → walk T n U ≤ C)
    (high : ∀ U, j < U.card → walk T n U ≤ D) (A B : Finset ℕ) :
    |crossMoment T A B v n - walk T n ∅ * (A.card*B.card:ℝ)| ≤
      C*levelMass T A B v j + D*levelMass T A B v H := by
  let a := fun U => walk T n U * crossTerm A B v U
  let f := fun U => |crossTerm A B v U|
  have e : crossMoment T A B v n - walk T n ∅*(A.card*B.card:ℝ) =
      ∑ U ∈ T.powerset.erase ∅, a U := by
    rw [cross_expand w,sub_eq_iff_eq_add,← cross_zero A B v]
    exact (sum_erase_add T.powerset a (by simp)).symm
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  have y (U : Finset ℕ) (i : U ∈ T.powerset.erase ∅) :
      |a U| ≤ (if U ∈ sections T j then C*f U else 0) +
        (if U ∈ sections T H then D*f U else 0) := by
    obtain ⟨t,l⟩ := mem_erase.mp i
    have s := mem_powerset.mp l
    have z : 0 ≤ f U := abs_nonneg _
    unfold a
    rw [abs_mul,abs_of_nonneg (walk_pos _ _ _)]
    by_cases m : U.card ≤ j
    · rw [ite_eq_left (mem_sections.mpr ⟨s,m⟩)]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (low U t m) z)
        (by split <;> positivity)
    · rw [ite_eq_right (fun q => m (mem_sections.mp q).2),zero_add]
      by_cases h : U.card ≤ H
      · rw [ite_eq_left (mem_sections.mpr ⟨s,h⟩)]
        exact mul_le_mul_of_nonneg_right (high U (not_le.mp m)) z
      have o : walk T n U = 0 := by
        by_contra r
        exact h ((walk_support r).2.1.trans u)
      rw [o,zero_mul]
      split <;> positivity
  apply (sum_le_sum y).trans
  rw [sum_add_distrib,← sum_filter,← sum_filter,levelMass,levelMass,mul_sum,mul_sum]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg (fun _ i => (mem_filter.mp i).2)
    (fun _ _ _ => mul_nonneg c (abs_nonneg _)))
    (sum_le_sum_of_subset_of_nonneg (fun _ i => (mem_filter.mp i).2)
    (fun _ _ _ => mul_nonneg d (abs_nonneg _)))

theorem even_error (w : ∀ p ∈ T, v p ^ 2 = 1) (p : 0 ≤ b) (q : b ≤ 1)
    (h : ((2*r:ℕ):ℝ) ≤ b^2*(T.card-(2*r:ℕ):ℝ)) (u : 2*r ≤ H) (j : ℕ) (A B : Finset ℕ) :
    |crossMoment T A B v (2*r) - walk T (2*r) ∅ * (A.card*B.card:ℝ)| ≤
      walk T (2*r) ∅ * (b^2*levelMass T A B v j + b^j*levelMass T A B v H) := by
  have t := walk_pos T (2*r) ∅
  rw [mul_add,← mul_assoc _ (b^2),← mul_assoc _ (b^j)]
  apply walk_error (j := j) (n := 2*r) w (by positivity) (by positivity) u
  · intro U ne _
    by_cases i : walk T (2*r) U = 0
    · rw [i];positivity
    have e := (walk_support i).2.2
    have a := card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    rw [mul_comm (walk T (2*r) ∅)]
    exact (walk_even_bound p h U).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p q (by omega : 2 ≤ U.card)) t)
  · intro U a
    rw [mul_comm (walk T (2*r) ∅)]
    exact (walk_even_bound p h U).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p q a.le) t)

theorem odd_error (w : ∀ p ∈ T, v p ^ 2 = 1) (p : 0 ≤ b) (q : b ≤ 1)
    (h : ((2*r:ℕ):ℝ) ≤ b^2*(T.card-(2*r:ℕ):ℝ)) (u : 2*r+1 ≤ H) (j : ℕ) (A B : Finset ℕ) :
    |crossMoment T A B v (2*r+1)| ≤
      ((2*r:ℕ)+1:ℝ)*walk T (2*r) ∅ * (levelMass T A B v j + b^j*levelMass T A B v H) := by
  have t := walk_pos T (2*r) ∅
  have a := walk_error (A := A) (B := B) (j := j) w
    (by positivity : 0 ≤ ((2*r:ℕ)+1:ℝ)*walk T (2*r) ∅)
    (by positivity : 0 ≤ ((2*r:ℕ)+1:ℝ)*walk T (2*r) ∅ * b^j) u
  rw [odd_empty,zero_mul,sub_zero] at a
  rw [mul_add,← mul_assoc _ (b^j)]
  apply a
  · intro U _ _
    apply (walk_odd_bound p h U).trans
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ p q)) t
  · intro U x
    apply (walk_odd_bound p h U).trans
    rw [mul_right_comm _ (walk T (2*r) ∅)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one p q (by omega)) (by positivity)) t

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {T A B : Finset ℕ} {v : ℕ → ℝ} {r H j : ℕ} {b D M E : ℝ}

theorem moment_poly {s : ℝ} (a : 0 < D) (e : s ≤ D) (r : ℕ) :
    2*D*s^(2*(r+1)) + s^(2*(r+1)+1) ≤ 12*D^3*s^(2*r) := by
  have p : 0 ≤ s^(2*r) := by rw [pow_mul]; positivity
  have h : (2*D+s)*s^2 ≤ 12*D^3 := by
    rcases le_total s (-2*D) with x|x
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (by positivity)
    have y : s^2 ≤ (2*D)^2 := by nlinarith
    linarith only [mul_le_mul (by linarith : 2*D+s ≤ 3*D) y (sq_nonneg _) (by positivity)]
  rw [pow_succ,Nat.mul_succ,pow_add]
  linarith only [mul_le_mul_of_nonneg_right h p]

theorem moment_ceiling (a : 0 < D) (e : ∀ x ∈ A, ∀ y ∈ B, agreement T v x y ≤ D)
    (r : ℕ) :
    2*D*crossMoment T A B v (2*(r+1)) + crossMoment T A B v (2*(r+1)+1) ≤
      12*D^3*crossMoment T A B v (2*r) := by
  simp only [crossMoment,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ i => sum_le_sum fun _ o => moment_poly a (e _ i _ o) r

theorem positive_score (u : 2*r ≤ T.card) (a : 0 < D) (p : 0 < M)
    (h : 64*D^2 ≤ ((2*r:ℕ)+1:ℝ)*(T.card-(2*r:ℕ):ℝ))
    (e : crossMoment T A B v (2*r) ≤ 2 * walk T (2*r) ∅ * M)
    (f : 3/4 * walk T (2*(r+1)) ∅ * M ≤ crossMoment T A B v (2*(r+1)))
    (g : -(D/2)*walk T (2*(r+1)) ∅ * M ≤ crossMoment T A B v (2*(r+1)+1)) :
    ∃ x ∈ A, ∃ y ∈ B, D < agreement T v x y := by
  by_contra! t
  have i := return_pos u
  have z : 64*D^2*walk T (2*r) ∅ ≤ walk T (2*(r+1)) ∅ := by
    rw [Nat.mul_succ]
    exact (mul_le_mul_of_nonneg_right h i.le).trans (walk_return _ _)
  have b := moment_ceiling a t r
  linarith only [b,g,mul_le_mul_of_nonneg_left f a.le,mul_le_mul_of_nonneg_right z
    (mul_pos a p).le,mul_le_mul_of_nonneg_left e (pow_pos a 3).le,
    show 0 < D^3*walk T (2*r) ∅*M by positivity]

theorem near_even (w : ∀ p ∈ T, v p ^ 2 = 1) (s : 0 ≤ b) (q : b ≤ 1)
    (h : ((2*r:ℕ):ℝ) ≤ b^2*(T.card-(2*r:ℕ):ℝ)) (u : 2*r ≤ H)
    (m : b^2*levelMass T A B v j + b^j*levelMass T A B v H ≤ (A.card*B.card:ℝ)/4) :
    3/4*walk T (2*r) ∅*(A.card*B.card:ℝ) ≤ crossMoment T A B v (2*r) ∧
    crossMoment T A B v (2*r) ≤ 2*walk T (2*r) ∅*(A.card*B.card:ℝ) := by
  have t := walk_pos T (2*r) ∅
  obtain ⟨y,z⟩ := abs_le.mp ((even_error w s q h u j A B).trans (mul_le_mul_of_nonneg_left m t))
  constructor <;> linarith only [y,z,show 0 ≤ walk T (2*r) ∅*(A.card*B.card:ℝ) by positivity]

theorem enough_score (w : ∀ p ∈ T, v p ^ 2 = 1) (s : 0 ≤ b) (q : b ≤ 1)
    (a : 0 < D) (p : 0 < (A.card*B.card:ℝ)) (u : 2*(r+1)+1 ≤ H)
    (c : 64*D^2 ≤ ((2*r:ℕ)+1:ℝ)*(T.card-(2*r:ℕ):ℝ))
    (h : ((2*(r+1):ℕ):ℝ) ≤ b^2*(T.card-(2*(r+1):ℕ):ℝ))
    (m : b^2*levelMass T A B v j + b^j*levelMass T A B v H ≤ (A.card*B.card:ℝ)/4)
    (l : ((2*(r+1):ℕ)+1:ℝ) * (levelMass T A B v j + b^j*levelMass T A B v H) ≤
      D/2*(A.card*B.card:ℝ)) : ∃ x ∈ A, ∃ y ∈ B, D < agreement T v x y := by
  have y : 2*r ≤ T.card := by
    have f : 0 < (T.card-(2*r:ℕ):ℝ) :=
      pos_of_mul_pos_right ((by positivity : 0 < 64*D^2).trans_le c) (by positivity)
    exact_mod_cast (sub_pos.mp f).le
  have h' : ((2*r:ℕ):ℝ) ≤ b^2*(T.card-(2*r:ℕ):ℝ) := by
    rw [Nat.mul_succ,Nat.cast_add,Nat.cast_ofNat] at h
    linarith only [h,sq_nonneg b]
  refine positive_score y a p c (near_even w s q h' (by omega) m).2
    (near_even w s q h (by omega) m).1 ?_
  have d := (abs_le.mp (odd_error w s q h u j A B)).1
  linarith only [d,mul_le_mul_of_nonneg_left l (walk_pos T (2*(r+1)) ∅)]

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def bias (X : ℕ) := Real.sqrt (triple X/F X)
def depthAt (X : ℕ) := ⌊L X*bias X^2/64⌋₊
def targetScore (X k : ℕ) := bias X*(pool k).card/256

theorem bias_small {ε : ℝ} (a : 0 < ε) : ∀ᶠ X : ℕ in atTop, bias X ≤ ε := by
  filter_upwards [triple_power 1 (pow_pos a 2),good_logs] with X b u
  rw [pow_one] at b
  exact (Real.sqrt_le_iff).mpr ⟨a.le,(div_le_iff₀ u.2.2).mpr b⟩

namespace Samples
variable {X k : ℕ} (s : Samples X k)
include s

theorem bias_range : 0 < bias X ∧ bias X ≤ 1/2 ∧ (bias X)^2 * F X = triple X := by
  have p : 0 < F X := s.high.fp
  have t : 0 < triple X := s.high.gp
  refine ⟨sqrt_pos.mpr (by positivity),?_,?_⟩
  · rw [bias,sqrt_le_iff,div_le_iff₀ p]
    exact ⟨by norm_num,by change log (F X) ≤ _;linarith [s.high.short]⟩
  rw [bias,Real.sq_sqrt (by positivity),div_mul_cancel₀ _ p.ne']

theorem bias_large : 100000 ≤ L X*bias X^2 := by
  have a : 10000 ≤ triple X := s.high.large
  linarith only [s.bias_range.2.2,a,mul_le_mul_of_nonneg_right s.high.roomy (sq_nonneg (bias X))]

theorem depth_window :
    L X*bias X^2/64 ≤ ((2*depthAt X:ℕ)+1:ℝ) ∧
    ((2*(depthAt X+1):ℕ)+1:ℝ) ≤ L X*bias X^2/16 := by
  have l : 0 < L X := s.high.lp
  have t : (depthAt X:ℝ) ≤ L X*bias X^2/64 := Nat.floor_le (by positivity)
  have u : L X*bias X^2/64 < (depthAt X:ℝ)+1 := Nat.lt_floor_add_one _
  push_cast
  constructor <;> linarith only [u,t,s.bias_large]

theorem depth_high : 2*(depthAt X+1)+1 ≤ upperCut X := by
  have j := s.single
  have a : 10000 ≤ triple (3*X) := j.large
  have b : log (triple (3*X)) ≤ triple (3*X)/100 := j.slow
  have t : triple (3*X)/2 ≤ headroom (triple (3*X))-1 := by unfold headroom;linarith
  have u : L (3*X) * (headroom (triple (3*X))-1) ≤
      (upperCut X:ℝ) * (2*F (3*X)*log 2) := j.degree_range.1
  have w : F (3*X) ≤ F X+2 := (s.high.length_logs s.lengths.1.1 s.lengths.1.2).2.1
  have e : F (3*X) ≤ 2*F X := by linarith [s.high.high]
  have l := mul_le_mul (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) e j.fp.le zero_le_one
  have y : triple X ≤ triple (3*X) := (s.high.length_logs s.lengths.1.1 s.lengths.1.2).2.2.1
  have p := mul_le_mul s.lengths.1.1 y s.high.gp.le j.lp.le
  have o : L X * triple X / 8 ≤ (upperCut X:ℝ)*F X := by
    linarith only [u,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (upperCut X)),
      mul_le_mul_of_nonneg_left t j.lp.le,p]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_one]
  apply le_of_mul_le_mul_right _ (show 0 < F X from s.high.fp)
  linarith only [mul_le_mul_of_nonneg_right s.depth_window.2 s.high.fp.le,o,
    congrArg (L X * ·) s.bias_range.2.2,mul_pos s.high.lp s.high.gp]

end Samples

namespace Samples
variable {X k : ℕ} (s : Samples X k)
include s

theorem depth_limits :
    ((2*(depthAt X+1):ℕ)+1:ℝ) ≤ bias X^2 * (pool k).card/4 ∧
    bias X^2*(pool k).card/256 ≤ ((2*depthAt X:ℕ)+1:ℝ) := by
  have v := mul_le_mul_of_nonneg_right s.left (sq_nonneg (bias X))
  have w := mul_le_mul_of_nonneg_right s.poolSize.2 (sq_nonneg (bias X))
  constructor <;> linarith only [s.depth_window.1,s.depth_window.2,v,w,s.bias_large]

theorem depth_room :
    ((2*(depthAt X+1):ℕ):ℝ) ≤ bias X^2 * ((pool k).card-(2*(depthAt X+1):ℕ):ℝ) ∧
    64*(targetScore X k)^2 ≤ ((2*depthAt X:ℕ)+1:ℝ)*((pool k).card-(2*depthAt X:ℕ):ℝ) := by
  have p : 0 < ((pool k).card:ℝ) := by exact_mod_cast s.poolSize.1
  have b := s.bias_range
  have l : bias X^2 ≤ 1 := by nlinarith [b.1,b.2.1]
  have y : ((2*(depthAt X+1):ℕ):ℝ) ≤ (pool k).card/2 := by
    linarith only [mul_le_mul_of_nonneg_right l p.le,s.depth_limits.1,p]
  have u : ((pool k).card:ℝ)/2 ≤ ((pool k).card-(2*depthAt X:ℕ):ℝ) := by
    rw [Nat.mul_succ,Nat.cast_add,Nat.cast_ofNat] at y
    linarith only [y]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left y (sq_nonneg (bias X)),s.depth_limits.1,
      mul_nonneg (sq_nonneg (bias X)) p.le]
  unfold targetScore
  linarith only [mul_le_mul s.depth_limits.2 u (by positivity) (by positivity),
    mul_nonneg (sq_nonneg (bias X)) (sq_nonneg ((pool k).card:ℝ))]

theorem score_pos : 0 < targetScore X k :=
  div_pos (mul_pos s.bias_range.1 (by exact_mod_cast s.poolSize.1)) (by norm_num)

theorem bias_decay : bias X^lowerCut X*(L X)^4 ≤ 1 := by
  obtain ⟨p,h,_⟩ := s.bias_range
  have l : 0 < L X := s.high.lp
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le h (lowerCut X))
    (by positivity : 0 ≤ (L X)^4)).trans
  rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one,
    ← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow,show log (L X) = F X from rfl]
  push_cast
  have c : 8*F X ≤ (lowerCut X:ℝ) := Nat.le_ceil _
  linarith only [c,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α := ℝ) (lowerCut X)),Nat.cast_nonneg (α := ℝ) (lowerCut X)]

end Samples

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def scoreCost (C : ℝ) := 512*(16*C+502)
def scoreMass (X : ℕ) (C : ℝ) (A B : Finset ℕ) :=
  (16*C+502)*size X*(A.card+B.card:ℝ)

variable {X k : ℕ} {C : ℝ} {A B : Finset ℕ} {v w : ℕ → ℝ}

theorem scoreCost_pos (p : 0 < C) : 0 < scoreCost C := by unfold scoreCost; positivity

theorem scoreMass_le (a : scoreCost C * bias X * size X ≤ A.card)
    (b : scoreCost C * bias X * size X ≤ B.card) :
    256*bias X*scoreMass X C A B ≤ (A.card*B.card:ℝ) := by
  unfold scoreMass
  unfold scoreCost at a b
  linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) B.card),
    mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) A.card)]

namespace Samples
variable (s : Samples X k)
include s

theorem score_errors (p : 0 < C) (g : Control X k (1/2) (1/4) C w)
    (a : A ⊆ primes X) (b : B ⊆ primes X) (u : ∀ p ∈ pool k, v p ^ 2 = 1) :
    bias X^2 * levelMass (pool k) A B v (lowerCut X) +
      bias X^lowerCut X * levelMass (pool k) A B v (upperCut X) ≤
        bias X^2*scoreMass X C A B ∧
    levelMass (pool k) A B v (lowerCut X) +
      bias X^lowerCut X * levelMass (pool k) A B v (upperCut X) ≤
        scoreMass X C A B := by
  obtain ⟨t,r,_⟩ := s.bias_range
  have l : 0 < L X := s.high.lp
  have j : bias X^lowerCut X * (L X)^3 ≤ bias X^2 := by
    apply le_of_mul_le_mul_left _ l
    linarith only [s.bias_decay,s.bias_large]
  have i := mul_le_mul_of_nonneg_left (s.middle_mass a b u)
    (show 0 ≤ bias X^lowerCut X by positivity)
  have y := s.low_mass p g a b u
  have z := mul_le_mul_of_nonneg_right j (show 0 ≤ size X * (A.card+B.card:ℝ) by positivity)
  unfold scoreMass
  constructor
  · linarith only [i,z,mul_le_mul_of_nonneg_left y (sq_nonneg (bias X))]
  · linarith only [i,z,y,mul_le_mul_of_nonneg_right (show bias X^2 ≤ 1 by nlinarith)
      (show 0 ≤ size X * (A.card+B.card:ℝ) by positivity)]

theorem score_pair (p : 0 < C) (g : Control X k (1/2) (1/4) C w)
    (a : A ⊆ primes X) (b : B ⊆ primes X) (u : ∀ p ∈ pool k, v p ^ 2 = 1)
    (m : scoreCost C*bias X*size X ≤ A.card) (n : scoreCost C*bias X*size X ≤ B.card) :
    ∃ x ∈ A, ∃ y ∈ B, targetScore X k < agreement (pool k) v x y := by
  have t := scoreMass_le m n
  obtain ⟨h,r⟩ := s.score_errors p g a b u
  have j := s.depth_room
  obtain ⟨d,e,_⟩ := s.bias_range
  have i : 0 < (size X:ℝ) := by
    have x : 0 < (X:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt s.small)
    have l := (pos_of_mul_pos_left (x.trans_le s.count) s.high.lp.le)
    linarith only [l]
  have l : 0 < scoreCost C*bias X*size X := mul_pos (mul_pos (scoreCost_pos p) d) i
  have mass : 0 ≤ scoreMass X C A B := by unfold scoreMass;positivity
  have u' : 0 < (A.card*B.card:ℝ) := mul_pos (l.trans_le m) (l.trans_le n)
  apply enough_score (j := lowerCut X) u d.le (by linarith) s.score_pos u' s.depth_high j.2 j.1
  · linarith only [h,t,mul_le_mul_of_nonneg_right (show bias X^2 ≤ bias X by nlinarith) mass,u']
  · apply (mul_le_mul_of_nonneg_left r (by positivity :
      0 ≤ ((2*(depthAt X+1):ℕ)+1:ℝ))).trans
    apply (mul_le_mul_of_nonneg_right s.depth_limits.1 mass).trans
    unfold targetScore
    have q : 0 ≤ bias X*(pool k).card := by positivity
    linarith only [mul_le_mul_of_nonneg_left t q,mul_nonneg q u'.le]

end Samples

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def direction (J : Finset ℕ) (p : ℕ) : ℝ := if p ∈ J.image primeCol then -1 else 1

def sameAs (J : Finset ℕ) (x y j : ℕ) :=
  (primeTable x j ≠ primeTable y j ↔ j ∈ J)
def hits (k : ℕ) (J : Finset ℕ) (x y : ℕ) :=
  ((range k).filter (sameAs J x y)).card
def aligned (X k : ℕ) (J : Finset ℕ) (x y : ℕ) :=
  (1+bias X/1024)*k ≤ 2*(hits k J x y:ℝ)

variable {X k x y : ℕ} {A B J : Finset ℕ} {C : ℝ} {w : ℕ → ℝ}

theorem direction_sq (J : Finset ℕ) (p : ℕ) : direction J p ^ 2 = 1 := by
  unfold direction;split <;> norm_num

theorem direction_prime (J : Finset ℕ) (x y j : ℕ) :
    direction J (primeCol j) * corr columns x y (primeCol j) =
      2*(if sameAs J x y j then (1:ℝ) else 0)-1 := by
  have i : Function.Injective primeCol := Nat.nth_injective Nat.infinite_setOfPred_prime
  have a : primeCol j ∈ J.image primeCol ↔ j ∈ J := by
    constructor
    · intro h
      obtain ⟨l,u,e⟩ := mem_image.mp h
      exact i e ▸ u
    exact fun h => mem_image_of_mem _ h
  unfold direction sameAs primeTable corr columns
  simp only [a]
  by_cases u : j ∈ J <;> by_cases b : jacobiSym (primeCol j:ℤ) x = -1 <;>
    by_cases c : jacobiSym (primeCol j:ℤ) y = -1 <;> norm_num [u,b,c]

theorem agreement_hits (k : ℕ) (J : Finset ℕ) (x y : ℕ) :
    agreement (prefixSet k) (direction J) x y = 2*(hits k J x y:ℝ)-k := by
  have i : Function.Injective primeCol := Nat.nth_injective Nat.infinite_setOfPred_prime
  rw [agreement,prefixSet,sum_image i.injOn]
  simp_rw [direction_prime]
  rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one];rfl

theorem pool_loss (k : ℕ) (J : Finset ℕ) (x y : ℕ) :
    agreement (pool k) (direction J) x y ≤ 2*(hits k J x y:ℝ)-k+1 := by
  rw [← agreement_hits,show pool k = (prefixSet k).erase 2 from pool_eq k,agreement,agreement]
  by_cases h : 2 ∈ prefixSet k
  · rw [← sum_erase_add _ _ h]
    have p := corr_binary (cols_binary _) x y 2 h
    have f : (direction J 2 * corr columns x y 2)^2 = 1 := by rw [mul_pow,direction_sq,p,mul_one]
    nlinarith
  rw [erase_eq_of_notMem h]
  linarith

theorem Samples.full_score (s : Samples X k) :
    bias X*k/1024+1 ≤ targetScore X k := by
  have t := s.bias_range
  have l : 0 < L X := s.high.lp
  have h : bias X^2 ≤ bias X := by nlinarith [t.1,t.2.1]
  have e : 1 ≤ ((pool k).card:ℝ) := by exact_mod_cast s.poolSize.1
  have i := (Nat.cast_le (α := ℝ)).mpr (pool_card k)
  rw [Nat.cast_add,Nat.cast_one] at i
  have y := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ 2*(pool k).card by linarith) t.1.le
  unfold targetScore
  linarith only [y,mul_le_mul_of_nonneg_right s.left t.1.le,s.bias_large,
    mul_le_mul_of_nonneg_left h l.le]

theorem Samples.aligned_pair (s : Samples X k) (p : 0 < C)
    (g : Control X k (1/2) (1/4) C w) (a : A ⊆ primes X) (b : B ⊆ primes X)
    (m : scoreCost C*bias X*size X ≤ A.card) (n : scoreCost C*bias X*size X ≤ B.card)
    (J : Finset ℕ) : ∃ x ∈ A, ∃ y ∈ B, aligned X k J x y := by
  obtain ⟨x,i,y,j,u⟩ := s.score_pair p g a b (v := direction J)
    (fun l _ => direction_sq J l) m n
  exact ⟨x,i,y,j,by unfold aligned;linarith only [u,s.full_score,pool_loss k J x y]⟩

theorem hits_empty (k x y : ℕ) :
    hits k ∅ x y = ((range k).filter (fun j => primeTable x j = primeTable y j)).card := by
  unfold hits
  congr 1
  ext j
  simp [sameAs]

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def DistinctPairs (A B : Finset ℕ) (R : ℕ → ℕ → Prop) (m : ℕ) : Prop :=
  ∃ U ⊆ A, U.card = m ∧ ∃ f : ℕ → ℕ, Set.InjOn f U ∧
    ∀ x ∈ U, f x ∈ B ∧ R x (f x)

variable {P A B : Finset ℕ} {R : ℕ → ℕ → Prop} {M : ℝ} {m : ℕ}

theorem greedy (e : ∀ A ⊆ P, ∀ B ⊆ P, M ≤ A.card → M ≤ B.card → ∃ x ∈ A, ∃ y ∈ B, R x y)
    (a : A ⊆ P) (b : B ⊆ P) (u : (m:ℝ)+M ≤ A.card) (v : (m:ℝ)+M ≤ B.card) :
    DistinctPairs A B R m := by
  induction m generalizing A B with
  | zero => exact ⟨∅,empty_subset _,rfl,id,Function.injective_id.injOn,by simp⟩
  | succ m ih =>
    rw [Nat.cast_succ] at u v
    obtain ⟨x,i,y,j,r⟩ := e A a B b (by linarith) (by linarith)
    have h : (m:ℝ)+M ≤ (A.erase x).card := by
      rw [card_erase_of_mem i,Nat.cast_sub (card_pos.mpr ⟨_,i⟩),Nat.cast_one]
      linarith only [u]
    have g : (m:ℝ)+M ≤ (B.erase y).card := by
      rw [card_erase_of_mem j,Nat.cast_sub (card_pos.mpr ⟨_,j⟩),Nat.cast_one]
      linarith only [v]
    obtain ⟨U,l,q,f,s,t⟩ := ih ((erase_subset x A).trans a) ((erase_subset y B).trans b) h g
    have n : x ∉ U := fun w => (notMem_erase _ _) (l w)
    let F := fun z => if z = x then y else f z
    have k (z : ℕ) (w : z ∈ U) : F z = f z := ite_eq_right (mem_erase.mp (l w)).1
    have d : F x = y := by simp [F]
    refine ⟨insert x U,insert_subset i (l.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem n,q],F,?_,?_⟩
    · intro c o z p eq
      change c ∈ insert x U at o
      change z ∈ insert x U at p
      rcases mem_insert.mp o with oe|ou <;> rcases mem_insert.mp p with pe|pu
      · exact oe.trans pe.symm
      · subst c
        exact False.elim ((mem_erase.mp (t _ pu).1).1 ((k _ pu).symm.trans (eq.symm.trans d)))
      · subst z
        exact False.elim ((mem_erase.mp (t _ ou).1).1 ((k _ ou).symm.trans (eq.trans d)))
      · exact s ou pu ((k _ ou).symm.trans (eq.trans (k _ pu)))
    · intro z o
      rcases mem_insert.mp o with rfl|o
      · rw [d];exact ⟨j,r⟩
      rw [k _ o]
      exact ⟨(mem_erase.mp (t _ o).1).2,(t _ o).2⟩

theorem alignment :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∀ J : Finset ℕ, ∀ A ⊆ primes X, ∀ B ⊆ primes X, ∀ m : ℕ,
        (m:ℝ)+D*bias X*size X ≤ min (A.card:ℝ) B.card →
          DistinctPairs A B (aligned X (cols X t) J) m := by
  obtain ⟨C,p,f⟩ := prime_majorant (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/4) (by norm_num)
  refine ⟨scoreCost C,scoreCost_pos p,?_⟩
  filter_upwards [f,samples] with X g s
  intro t ti tj J A a B b m h
  obtain ⟨w,r⟩ := g t ti tj
  exact greedy (fun _ u _ v i j => (s t ti tj).aligned_pair p r u v i j J)
    a b (le_min_iff.mp h).1 (le_min_iff.mp h).2

theorem half_sides (X : ℕ) : ∃ z ∈ cuts X,
    (size X:ℝ)/2-1 ≤ min ((lo (primes X) z).card:ℝ) (hi (primes X) z).card := by
  let P := primes X
  have h : P.card/2 ≤ freq (fun _ => ()) P () := by simp [freq];omega
  obtain ⟨z,a,e⟩ := freq_prefix (X := X) (Y := 2*X) (fun _ => ())
    (by omega) (P := P) (filter_subset _ _) h
  have b : (lo P z).card = P.card/2 := by simpa only [freq,filter_true] using e
  have v := split_card P z
  have i : (P.card:ℝ) ≤ 2*(lo P z).card+1 := by exact_mod_cast
    (show P.card ≤ 2*(lo P z).card+1 by omega)
  have j : ((lo P z).card:ℝ) ≤ (hi P z).card := by exact_mod_cast
    (show (lo P z).card ≤ (hi P z).card by omega)
  refine ⟨z,a,?_⟩
  change (P.card:ℝ)/2-1 ≤ min ((lo P z).card:ℝ) (hi P z).card
  exact le_min (by linarith only [i]) (by linarith only [i,j])

theorem alignment_median {ε : ℝ} (a : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∃ z ∈ cuts X, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∀ J : Finset ℕ, ∀ m : ℕ, 2*(m:ℝ) ≤ (1-ε)*size X →
        DistinctPairs (lo (primes X) z) (hi (primes X) z) (aligned X (cols X t) J) m := by
  obtain ⟨D,p,h⟩ := alignment
  filter_upwards [h,bias_small (by positivity : 0 < ε/(4*D)),eventually_size,
    L_top.eventually (eventually_ge_atTop (4/ε))] with X f y g u
  obtain ⟨z,b,v⟩ := half_sides X
  refine ⟨z,b,?_⟩
  intro t ti tj J m e
  apply f t ti tj J _ (filter_subset _ _) _ (filter_subset _ _) m
  rw [le_div_iff₀ (by positivity)] at y
  apply le_trans _ v
  have l : 4/ε ≤ size X := u.trans (by unfold L;linarith [g.2.1,g.2.2.2])
  linarith only [e,(div_le_iff₀ a).mp l,
    mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α := ℝ) (size X))]

theorem alignment_quota :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∃ z ∈ cuts X, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      DistinctPairs (lo (primes X) z) (hi (primes X) z)
        (fun x y => (1+bias X/1024)*cols X t ≤
          2*(((range (cols X t)).filter (fun j => primeTable x j = primeTable y j)).card:ℝ))
        (quota X) := by
  filter_upwards [alignment_median (by norm_num : (0:ℝ)<1/2),eventually_quota,
    L_top.eventually (eventually_ge_atTop 4)] with X v q l
  obtain ⟨z,b,w⟩ := v
  refine ⟨q.1,z,b,?_⟩
  intro t i j
  have y : 0 < L X := by linarith
  have u : (quota X:ℝ)*L X ≤ size X := (le_div_iff₀ y).mp (Nat.floor_le (by positivity))
  have h : 2*(quota X:ℝ) ≤ (1-1/2)*(size X:ℝ) := by
    linarith only [u,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) (quota X))]
  simpa only [DistinctPairs,aligned,hits_empty] using w t i j ∅ _ h

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def SameTests (D : Masks) (x y : ℕ) := ∀ U ∈ D, walsh (primeTable x) U = walsh (primeTable y) U

def Reserve (X z h : ℕ) (D : Masks) :=
  DistinctPairs (lo (primes X) z) (hi (primes X) z) (SameTests D) h

variable {A B T E : Finset ℕ} {X z z' h m : ℕ} {D : Masks} {f : ℕ → ℕ}

theorem Separated.reserve (s : Separated X h z D) : Reserve X z h D := by
  obtain ⟨A,a,B,b,i,j,_,f,u,t⟩ := s
  obtain ⟨p,c⟩ := mem_powersetCard.mp a
  have r := (mem_powersetCard.mp b).1
  exact ⟨A,(fun _ d => mem_filter.mpr ⟨p d,i _ d⟩),c,f,u,
    fun q d => ⟨mem_filter.mpr ⟨r (t q d).1,not_le.mpr (j _ (t q d).1)⟩,(t q d).2⟩⟩

theorem trim_pair (i : Set.InjOn f T) (E : Finset ℕ) (a : h+2*E.card ≤ T.card) :
    ∃ V ⊆ T, V.card = h ∧ ∀ x ∈ V, x ∉ E ∧ f x ∉ E := by
  let R := T.filter fun x => f x ∈ E
  have u : R.card ≤ E.card := by
    rw [← card_image_of_injOn (i.mono (show (R:Set ℕ) ⊆ T from filter_subset _ _))]
    exact card_le_card (image_subset_iff.mpr fun _ y => (mem_filter.mp y).2)
  have e : h ≤ (T \ (R ∪ E)).card := by
    have b := card_le_card (show T ⊆ (T \ (R ∪ E)) ∪ (R ∪ E) from
      fun x y => by by_cases w : x ∈ R ∪ E <;> simp [y,w])
    have c := card_union_le (T \ (R ∪ E)) (R ∪ E)
    have d := card_union_le R E
    omega
  obtain ⟨V,v,b⟩ := exists_subset_card_eq e
  refine ⟨V,v.trans sdiff_subset,b,?_⟩
  intro x y
  obtain ⟨p,q⟩ := mem_sdiff.mp (v y)
  exact ⟨fun j => q (mem_union_right _ j),fun j => q (mem_union_left _ (mem_filter.mpr ⟨p,j⟩))⟩

theorem Reserve.fresh (s : Reserve X z m D) (E : Finset ℕ) (a : h+2*E.card ≤ m) :
    DistinctPairs (lo (primes X) z \ E) (hi (primes X) z \ E) (SameTests D) h := by
  obtain ⟨U,u,j,f,i,b⟩ := s
  obtain ⟨V,v,c,y⟩ := trim_pair i E (a.trans j.ge)
  exact ⟨V,(fun _ e => mem_sdiff.mpr ⟨u (v e),(y _ e).1⟩),c,f,i.mono v,
    fun _ e => ⟨mem_sdiff.mpr ⟨(b _ (v e)).1,(y _ e).2⟩,(b _ (v e)).2⟩⟩

def cutIndex (X h z : ℕ) := (lo (primes X) z).card/h

theorem cut_distance (p : 0 < h) (t : cutIndex X h z = cutIndex X h z') :
    ∃ E : Finset ℕ, E.card ≤ h ∧ ∀ q ∈ primes X, q ∉ E → (q ≤ z ↔ q ≤ z') := by
  let P := primes X
  have u (a b : ℕ) (e : a ≤ b) (f : cutIndex X h a = cutIndex X h b) :
      ∃ E : Finset ℕ, E.card ≤ h ∧ ∀ q ∈ P, q ∉ E → (q ≤ a ↔ q ≤ b) := by
    have i : lo P a ⊆ lo P b := fun _ x => mem_filter.mpr ⟨(mem_filter.mp x).1,(mem_filter.mp x).2.trans e⟩
    refine ⟨lo P b \ lo P a,?_,?_⟩
    · rw [card_sdiff_of_subset i]
      have j : h*((lo P a).card/h) = h*((lo P b).card/h) := congrArg (h*·) f
      have r := Nat.mod_lt (lo P b).card p
      have s := Nat.div_add_mod (lo P a).card h
      have d := Nat.div_add_mod (lo P b).card h
      omega
    intro q v n
    refine ⟨fun r => r.trans e,fun r => ?_⟩
    by_contra o
    exact n (mem_sdiff.mpr ⟨mem_filter.mpr ⟨v,r⟩,fun y => o (mem_filter.mp y).2⟩)
  rcases le_total z z' with j|j
  · exact u _ _ j t
  obtain ⟨E,e,v⟩ := u _ _ j t.symm
  exact ⟨E,e,fun q l i => (v q l i).symm⟩

theorem Reserve.move (s : Reserve X z (4*h) D) (p : 0 < h)
    (t : cutIndex X h z = cutIndex X h z') : Reserve X z' (2*h) D := by
  obtain ⟨E,e,y⟩ := cut_distance p t
  obtain ⟨U,u,j,f,i,b⟩ := s.fresh (h := 2*h) E (by omega)
  refine ⟨U,?_,j,f,i,?_⟩
  · intro q a
    obtain ⟨l,n⟩ := mem_sdiff.mp (u a)
    obtain ⟨r,v⟩ := mem_filter.mp l
    exact mem_filter.mpr ⟨r,(y q r n).mp v⟩
  intro q a
  obtain ⟨l,n⟩ := mem_sdiff.mp (b q a).1
  obtain ⟨r,v⟩ := mem_filter.mp l
  exact ⟨mem_filter.mpr ⟨r,fun g => v ((y _ r n).mpr g)⟩,(b q a).2⟩

theorem Reserve.fewer (s : Reserve X z h D) {H : Masks} (u : H ⊆ D) : Reserve X z h H := by
  obtain ⟨U,a,l,f,i,b⟩ := s
  exact ⟨U,a,l,f,i,fun q v => ⟨(b q v).1,fun _ t => (b q v).2 _ (u t)⟩⟩

end
end GoldbachResearchWide.PF06.Balance
