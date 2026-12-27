import Conjectures.TriangleLogSaving.Pf06Tail.Part22

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def remaining (X : ℕ) := spread X*(size X:ℝ)^2
def columnLoss (C : ℝ) := 192*C+41026

namespace Samples
variable {X k d z : ℕ} {C ρ c : ℝ} {w : ℕ → ℝ} (s : Samples X k)
include s

theorem spread_budget : (size X:ℝ)^2 ≤ L X * remaining X := by
  have l : 0 < L X := s.high.lp
  have t : 10000 ≤ triple X := s.high.large
  have u : 1 ≤ (triple X)^2 := by nlinarith
  have v : 1 ≤ L X * spread X := by
    rw [spread,← mul_div_assoc,one_le_div s.high.fp]
    linarith only [mul_le_mul_of_nonneg_left u l.le,s.high.roomy,l]
  rw [remaining,← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) v

theorem first_expense (n : L X ≤ size X) (y : (∑ q ∈ primes X, side z q)^2 ≤ 1) :
    (∑ q ∈ primes X, side z q)^2 ≤ remaining X := by
  apply y.trans
  apply le_of_mul_le_mul_left _ (show 0 < L X from s.high.lp)
  apply le_trans _ s.spread_budget
  nlinarith [s.lp]

theorem low_expense (a : 0 < C) (g : Control X k (1/2) (1/4) C w)
    (h : (d:ℝ) ≤ 3*unitAt X) (z : ℕ) :
    (d:ℝ)/(pool k).card * totalLayer columns (pool k) (primes X) (side z) (lowerCut X) ≤
      (192*C+24)*remaining X := by
  have q := (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans s.ratio
  apply (mul_le_mul_of_nonneg_left (s.low_bound a g z) (by positivity : 0 ≤ (d:ℝ)/(pool k).card)).trans
  apply (mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ (32*C+4)*(size X:ℝ)^2)).trans
  unfold remaining
  exact le_of_eq (by ring)

theorem mid_expense (g : 100*(triple X)^6 ≤ F X) (h : (d:ℝ) ≤ 3*unitAt X) (z : ℕ) :
    ((d:ℝ)/(pool k).card)^lowerCut X *
      totalLayer columns (pool k) (primes X) (side z) (upperCut X) ≤ 1000*remaining X := by
  apply (mul_le_mul_of_nonneg_left (s.mid_bound z)
    (by positivity : 0 ≤ ((d:ℝ)/(pool k).card)^lowerCut X)).trans
  apply le_of_mul_le_mul_left _ (show 0 < L X from s.high.lp)
  linarith only [mul_le_mul_of_nonneg_right (s.mid_decay g h)
    (sq_nonneg (size X:ℝ)),s.spread_budget]

theorem high_expense (h : (d:ℝ) ≤ 3*unitAt X) :
    (1+4*radius X)^d*((size X:ℝ)^2 / 2^upperCut X) ≤ remaining X := by
  apply le_of_mul_le_mul_left _ (show 0 < L X from s.high.lp)
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (s.upper_decay h) (sq_nonneg (size X:ℝ)),
    mul_le_mul_of_nonneg_right s.spread_budget (by positivity : 0 ≤ (2:ℝ)^upperCut X)]

theorem pair_expense (m : pairCut X ≤ (pool k).card)
    (e : price X d*(L X)^5 ≤ exp (exponentAt (8*X^2))) :
    price X d * momentPair columns (pool k) (primes X) (pairCut X) ≤ 40000*remaining X := by
  have l : 0 < L X := s.high.lp
  apply le_of_mul_le_mul_left _ (pow_pos l 5)
  have a := (mul_le_mul_of_nonneg_left e
    (moment_nonneg columns (pool k) (primes X) (pairCut X))).trans (s.moment_bound m)
  linarith only [a,mul_le_mul_of_nonneg_left s.spread_budget (by positivity : 0 ≤ (L X)^4)]

end Samples

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def squaredDeficit (X z : ℕ) (W : Finset ℕ) :=
  imbalance (shape columns W) (primes X) z ^ 2

variable {X z k d : ℕ} {ρ c C : ℝ}

theorem Samples.odd_average {w : ℕ → ℝ} (s : Samples X k) (a : 0 < C)
    (b : Control X k (1/2) (1/4) C w) (n : L X ≤ size X)
    (y : (∑ q ∈ primes X, side z q)^2 ≤ 1)
    (g : 100*(triple X)^6 ≤ F X) (p : 0 < ρ) (u : 16*fee X ≤ ρ*triple X)
    (v : (c * log 2 + 3*ρ)*unitAt X ≤ 2*rateAt X)
    (w' : c < 1/(log 2)^2) (h : (d:ℝ) ≤ c*unitAt X) :
    (∑ W ∈ (pool k).powersetCard d, squaredDeficit X z W) ≤
      ((pool k).card.choose d:ℝ)*(columnLoss C*remaining X) := by
  have l : 0 < unitAt X := by rw [value_eq]; exact mul_pos s.high.lp s.ratio_pos
  have r := h.trans (mul_le_mul_of_nonneg_right (width_three w') l.le)
  obtain ⟨aa,bb⟩ := s.short g r
  obtain ⟨cc,dd⟩ := s.short g s.pair_short
  apply (column_budget (cols_binary _) (primes X) z bb dd s.wide_range.1 s.wide_range.2 aa cc
    s.poolSize.1 (upperCut X) (lowerCut X)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have t := s.pair_expense dd (s.pair_decay p u v h)
  unfold price at t
  rw [budgetSum,show (primes X).card = size X from rfl,columnLoss]
  linarith only [s.first_expense n y,s.low_expense a b r z,s.mid_expense g r z,
    s.high_expense r,t]

def prefixSet (k : ℕ) := (range k).image primeCol

theorem prefix_card (k : ℕ) : (prefixSet k).card = k := by
  rw [prefixSet,card_image_of_injective _ (show Function.Injective primeCol from
    Nat.nth_injective Nat.infinite_setOfPred_prime),card_range]

theorem sum_erase_column {T : Finset ℕ} {f : Finset ℕ → ℝ} {M : ℝ} (p : ℕ)
    (i : d ≤ T.card) (t : 0 < T.card) (a : 0 ≤ M) (b : ∀ W, f W ≤ M) :
    (∑ W ∈ T.powersetCard d, f W) ≤ (∑ W ∈ (T.erase p).powersetCard d, f W) +
      (T.card.choose d:ℝ) * ((d:ℝ)/T.card)*M := by
  by_cases m : p ∈ T
  · have e : (T.erase p).powersetCard d ⊆ T.powersetCard d := powersetCard_mono (erase_subset _ _)
    let H := T.powersetCard d \ (T.erase p).powersetCard d
    have j : H.card * (T.card:ℝ) = (T.card.choose d:ℝ)*d := by
      have c : H.card + ((T.erase p).powersetCard d).card = (T.powersetCard d).card :=
        card_sdiff_add_card_eq_card e
      rw [card_powersetCard,card_powersetCard,card_erase_of_mem m] at c
      have z := Nat.choose_mul_succ_eq (T.card - 1) d
      rw [Nat.sub_add_cancel t] at z
      exact_mod_cast (show H.card * T.card = T.card.choose d * d by
        have o := congrArg (fun n => n * T.card) c
        simp only [add_mul,z,Nat.mul_sub] at o
        have u := Nat.mul_le_mul_left (T.card.choose d) i
        omega)
    rw [← mul_div_assoc,← j,mul_div_cancel_right₀ _ (by positivity : (T.card:ℝ) ≠ 0),
      ← sum_sdiff e,add_comm (∑ W ∈ _ \ _, f W)]
    exact add_le_add_right (by simpa only [nsmul_eq_mul] using
      (sum_le_card_nsmul H f M (fun W _ => b W))) _
  rw [erase_eq_of_notMem m]
  exact le_add_of_nonneg_right (by positivity)

theorem deficit_bound (X z : ℕ) (W : Finset ℕ) :
    squaredDeficit X z W ≤ (size X:ℝ)^2 := by
  have v := mass_formula (shape columns W) (primes X) z
  change _ = ((size X:ℝ)-_)/2 at v
  unfold squaredDeficit
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
  linarith only [v,Nat.cast_nonneg (α := ℝ) (cap (shape columns W) (primes X) z)]

theorem Samples.full_average (s : Samples X k) (a : 0 < C)
    (h : (d:ℝ) ≤ 3*unitAt X) (i : d ≤ (pool k).card)
    (u : (∑ W ∈ (pool k).powersetCard d, squaredDeficit X z W) ≤
      ((pool k).card.choose d:ℝ)*(columnLoss C*remaining X)) :
    (∑ W ∈ (prefixSet k).powersetCard d, squaredDeficit X z W) ≤
      (k.choose d:ℝ)*((columnLoss C+6)*remaining X) := by
  have m : (pool k).card ≤ k := test_size k 8
  have t := sum_erase_column (T := prefixSet k) (d := d) 2 (by rw [prefix_card]; exact i.trans m)
    (by rw [prefix_card]; exact s.poolSize.1.trans_le m) (sq_nonneg _) (deficit_bound X z)
  rw [prefix_card,show (prefixSet k).erase 2 = pool k from (pool_eq k).symm] at t
  have q := (div_le_div_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)).trans
    ((div_le_div_of_nonneg_left ((Nat.cast_nonneg (α := ℝ) d).trans h)
      (by exact_mod_cast s.poolSize.1 : (0:ℝ) < (pool k).card) (Nat.cast_le.mpr m)).trans s.ratio)
  have m' := Nat.cast_le (α := ℝ) |>.mpr (Nat.choose_le_choose d m)
  have w : 0 ≤ columnLoss C*remaining X := by
    have := s.ratio_pos
    unfold columnLoss remaining
    positivity
  apply t.trans
  rw [add_mul,mul_add]
  apply add_le_add (u.trans (mul_le_mul_of_nonneg_right m' w))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [remaining,← mul_assoc]
  exact mul_le_mul_of_nonneg_right q (sq_nonneg _)

def columnDeficit (X z : ℕ) (J : Finset ℕ) := squaredDeficit X z (J.image primeCol)

theorem index_average (X z k d : ℕ) :
    (∑ J ∈ (range k).powersetCard d, columnDeficit X z J) ≤
      ∑ W ∈ (prefixSet k).powersetCard d, squaredDeficit X z W := by
  have j : Function.Injective primeCol := Nat.nth_injective Nat.infinite_setOfPred_prime
  have i : Function.Injective (fun J : Finset ℕ => J.image primeCol) := image_injective j
  have s : ((range k).powersetCard d).image (fun J => J.image primeCol) ⊆
      (prefixSet k).powersetCard d := by
    rw [image_subset_iff]
    intro J h
    obtain ⟨a,b⟩ := mem_powersetCard.mp h
    exact mem_powersetCard.mpr ⟨Finset.image_mono (f := primeCol) a,by rw [card_image_of_injective _ j,b]⟩
  unfold columnDeficit
  rw [← sum_image (f := squaredDeficit X z) i.injOn]
  exact sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sq_nonneg _

theorem column_mean (h : c < 1/(log 2)^2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ z ∈ cuts X, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∀ d : ℕ, (d:ℝ) ≤ c*unitAt X →
        d ≤ cols X t ∧
        (∑ J ∈ (range (cols X t)).powersetCard d, columnDeficit X z J) ≤
          ((cols X t).choose d:ℝ)*(D*remaining X) := by
  obtain ⟨ρ,p,a⟩ := draw_scale h
  obtain ⟨C,m,o⟩ := prime_majorant (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (0:ℝ)<1/4) (by norm_num)
  refine ⟨columnLoss C + 6,by unfold columnLoss;positivity,?_⟩
  filter_upwards [samples,o,eventually_size,sixth_small,fee_small p,rate_eventually a]
    with X i j b g u v
  obtain ⟨z,f,y⟩ := median_cut X
  refine ⟨z,f,?_⟩
  intro t ti tj d w
  have s := i t ti tj
  obtain ⟨r,e⟩ := j t ti tj
  have q := w.trans (mul_le_mul_of_nonneg_right (width_three h)
    (show 0 ≤ unitAt X by rw [value_eq]; exact (mul_pos s.high.lp s.ratio_pos).le))
  have cut := (s.short g q).2
  have n : L X ≤ size X := by unfold L;linarith [b.2.2.2,b.2.1]
  exact ⟨cut.trans (test_size _ _),(index_average _ _ _ _).trans
    (s.full_average m q cut (s.odd_average m e n y g p u v h w))⟩

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X z k d m q r : ℕ} {η c D : ℝ} {J U : Finset ℕ}

theorem preserve_column (s : shape columns (J.image primeCol) q =
    shape columns (J.image primeCol) r) (a : U ⊆ J) :
    walsh (primeTable q) U = walsh (primeTable r) U := by
  have t := (label_iff (cols_binary (J.image primeCol)) q r).mp (congrArg Subtype.val s)
  unfold walsh
  refine prod_congr rfl fun j u => ?_
  have h := t _ (mem_image_of_mem primeCol (a u))
  unfold columns at h
  unfold primeTable
  by_cases v : jacobiSym (primeCol j:ℤ) q = -1 <;>
    by_cases w : jacobiSym (primeCol j:ℤ) r = -1 <;> simp_all <;> norm_num at h

theorem pair_columns (v : m ≤ cap (shape columns (J.image primeCol)) (primes X) z) :
    Separated X m z J.powerset := by
  obtain ⟨A,u,B,y,e,g,h⟩ := pair_at _ _ v
  obtain ⟨r,i,a⟩ := fiber_match h
  have p : A ⊆ primes X := u.trans (filter_subset _ _)
  have q : B ⊆ primes X := y.trans (filter_subset _ _)
  have eq : A.image r = B := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun t b => (a t b).1) (by rw [card_image_of_injOn i,g,e])
  refine ⟨A,mem_powersetCard.mpr ⟨p,e⟩,B,mem_powersetCard.mpr ⟨q,g⟩,
    fun _ b => (mem_filter.mp (u b)).2,fun _ b => lt_of_not_ge (mem_filter.mp (y b)).2,
    ?_,r,i,fun l b => ⟨(a l b).1,fun _ t => preserve_column (a l b).2 (mem_powerset.mp t)⟩⟩
  intro U t
  rw [← eq,raw_eq,raw_eq,reading,reading,sum_image i]
  exact sum_congr rfl fun l b => preserve_column (a l b).2 (mem_powerset.mp t)

def missedColumns (X z k d : ℕ) (η : ℝ) :=
  ((range k).powersetCard d).filter fun J =>
    ¬∀ m : ℕ, 2*(m:ℝ) ≤ (1-η)*size X → Separated X m z J.powerset

def quotaMiss (X z k d : ℕ) := ((range k).powersetCard d).filter fun J =>
  ¬Separated X (quota X) z J.powerset

theorem missed_deficit (a : 0 < η) (v : J ∈ missedColumns X z k d η) :
    (η*size X)^2 ≤ columnDeficit X z J := by
  apply pow_le_pow_left₀ (by positivity)
  by_contra! h
  apply (mem_filter.mp v).2
  intro m b
  apply pair_columns
  have t := mass_formula (shape columns (J.image primeCol)) (primes X) z
  change _ = ((size X:ℝ)-_)/2 at t
  exact_mod_cast (show (m:ℝ) ≤ cap (shape columns (J.image primeCol)) (primes X) z by
    linarith only [b,h,t])

theorem missed_count (x : 0 < size X) (a : 0 < η)
    (h : (∑ J ∈ (range k).powersetCard d, columnDeficit X z J) ≤
      (k.choose d:ℝ)*(D*remaining X)) :
    (missedColumns X z k d η).card*η^2 ≤ (k.choose d:ℝ)*(D*spread X) := by
  have u := (sum_le_sum (fun J p => missed_deficit (J := J) (z := z) (d := d)
    (k := k) (X := X) a p)).trans ((sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans h)
  rw [sum_const,nsmul_eq_mul,mul_pow,remaining] at u
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (size X:ℝ)^2)
  linarith only [u]

theorem most_columns (h : c < 1/(log 2)^2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop, ∃ z ∈ cuts X, ∀ t : ℝ, 0 ≤ t → t ≤ 2 →
      ∀ d : ℕ, (d:ℝ) ≤ c*unitAt X →
        d ≤ cols X t ∧ ∀ η : ℝ, 0 < η →
          (missedColumns X z (cols X t) d η).card*η^2 ≤
            ((cols X t).choose d:ℝ)*(D*spread X) := by
  obtain ⟨D,a,f⟩ := column_mean h
  refine ⟨D,a,?_⟩
  filter_upwards [f,size_economy] with X b u
  obtain ⟨z,j,r⟩ := b
  refine ⟨z,j,?_⟩
  intro t v w d i
  obtain ⟨m,n⟩ := r t v w d i
  exact ⟨m,fun _ p => missed_count u.2.1 p n⟩

theorem quota_subset (x : 4 ≤ L X) : quotaMiss X z k d ⊆ missedColumns X z k d (1/2) := by
  intro J b
  obtain ⟨i,h⟩ := mem_filter.mp b
  have v : 0 < L X := by linarith
  have u : (quota X:ℝ)*L X ≤ size X := (le_div_iff₀ v).mp (Nat.floor_le (by positivity))
  exact mem_filter.mpr ⟨i,fun y => h (y _ (by
    linarith only [u,mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) (quota X))]))⟩

theorem column_quota (h : c < 1/(log 2)^2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∃ z ∈ cuts X,
      ∀ t : ℝ, 0 ≤ t → t ≤ 2 → ∀ d : ℕ, (d:ℝ) ≤ c*unitAt X →
        d ≤ cols X t ∧
        ((quotaMiss X z (cols X t) d).card:ℝ) ≤ ε*((cols X t).choose d:ℝ) := by
  obtain ⟨D,p,f⟩ := most_columns h
  intro ε a
  filter_upwards [f,spread_small (show 0 < ε/(4*D) by positivity),eventually_quota,
    L_top.eventually (eventually_ge_atTop 4)] with X b u q l
  obtain ⟨z,j,r⟩ := b
  refine ⟨q.1,z,j,?_⟩
  intro t v w d i
  obtain ⟨m,n⟩ := r t v w d i
  refine ⟨m,(Nat.cast_le.mpr (card_le_card (quota_subset l))).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at u
  linarith only [n _ (by norm_num : (0:ℝ)<1/2),
    mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) ((cols X t).choose d))]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def walk (T : Finset ℕ) : ℕ → Finset ℕ → ℝ
  | 0, U => if U = ∅ then 1 else 0
  | n+1, U => ∑ p ∈ T, walk T n (U ∆ {p})

variable {S T U : Finset ℕ} {p n : ℕ}

theorem walk_step (T : Finset ℕ) (n : ℕ) (U : Finset ℕ) :
    walk T (n+1) U = ∑ p ∈ T, walk T n (U ∆ {p}) := by rw [walk]

theorem walk_pos (T : Finset ℕ) (n : ℕ) (U : Finset ℕ) :
    0 ≤ walk T n U := by
  induction n generalizing U with
  | zero => simp [walk]; split <;> norm_num
  | succ n ih => rw [walk]; exact sum_nonneg fun _ _ => ih _

theorem walk_mono (s : S ⊆ T) (n : ℕ) (U : Finset ℕ) :
    walk S n U ≤ walk T n U := by
  induction n generalizing U with
  | zero => simp [walk]
  | succ n ih =>
    rw [walk,walk]
    exact (sum_le_sum (fun p _ => ih (U ∆ {p}))).trans
      (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => walk_pos _ _ _))

theorem toggle_present (h : p ∈ U) : U ∆ {p} = U.erase p := by
  ext a
  by_cases v : a = p <;> simp [v,mem_symmDiff,h]

theorem toggle_absent (h : p ∉ U) : U ∆ {p} = insert p U := by
  ext a
  by_cases v : a = p <;> simp [v,mem_symmDiff,h]

theorem walk_support (h : walk T n U ≠ 0) : U ⊆ T ∧ U.card ≤ n ∧ U.card % 2 = n % 2 := by
  induction n generalizing U with
  | zero =>
    have e : U = ∅ := by by_contra a; simp [walk,a] at h
    subst U
    simp
  | succ n ih =>
    rw [walk] at h
    obtain ⟨p,b,y⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨a,t,k⟩ := ih y
    have z := symmDiff_subset_union.trans (union_subset a (singleton_subset_iff.mpr b))
    rw [symmDiff_symmDiff_cancel_right] at z
    refine ⟨z,?_⟩
    by_cases e : p ∈ U
    · rw [toggle_present e,card_erase_of_mem e] at t k
      have := card_pos.mpr ⟨p,e⟩
      omega
    · rw [toggle_absent e,card_insert_of_notMem e] at t k
      omega

theorem walk_mark (v : p ∈ T) (n : ℕ) (U : Finset ℕ) :
    walk T (n+1) U ≤ walk (T.erase p) (n+1) U + (n+1:ℝ)*walk T n (U ∆ {p}) := by
  induction n generalizing U with
  | zero =>
    rw [walk_step T,walk_step (T.erase p),← sum_erase_add _ _ v,Nat.cast_zero,zero_add,one_mul]
    simp only [walk,le_refl]
  | succ n ih =>
    have a := sum_le_sum (s := T.erase p) fun q _ => ih (U ∆ {q})
    simp only [sum_add_distrib,← mul_sum,symmDiff_right_comm U _ {p}] at a
    have b := sum_le_sum_of_subset_of_nonneg (erase_subset p T)
      (f := fun q => walk T n (U ∆ {p} ∆ {q})) (fun _ _ _ => walk_pos _ _ _)
    rw [walk_step T (n+1),walk_step (T.erase p) (n+1),← sum_erase_add _ _ v,Nat.cast_succ]
    have c := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (n+1:ℝ))
    rw [← walk_step T n] at c
    linarith only [a,c]

theorem walk_delete (v : p ∈ U) (s : p ∈ T) (n : ℕ) :
    walk T (n+1) U ≤ (n+1:ℝ)*walk T n (U.erase p) := by
  have h : walk (T.erase p) (n+1) U = 0 := by
    by_contra a
    exact (notMem_erase _ _) ((walk_support a).1 v)
  simpa only [h,zero_add,toggle_present v] using walk_mark s n U

theorem walk_insert (v : p ∈ T) (n : ℕ) (U : Finset ℕ) :
    (n+1:ℝ)*walk (T.erase p) n U ≤ walk T (n+1) (U ∆ {p}) := by
  induction n generalizing U with
  | zero =>
    rw [Nat.cast_zero,zero_add,one_mul,walk_step T 0]
    have t := single_le_sum (f := fun q => walk T 0 (U ∆ {p} ∆ {q}))
      (fun _ _ => walk_pos _ _ _) v
    rw [symmDiff_symmDiff_cancel_right] at t
    exact (walk_mono (erase_subset _ _) _ _).trans t
  | succ n ih =>
    have a := sum_le_sum (s := T.erase p) fun q _ => ih (U ∆ {q})
    simp only [← mul_sum,symmDiff_right_comm U _ {p}] at a
    rw [← walk_step (T.erase p) n] at a
    rw [walk_step T (n+1),← sum_erase_add _ _ v,symmDiff_symmDiff_cancel_right,Nat.cast_succ]
    linarith only [a,walk_mono (erase_subset p T) (n+1) U]

theorem avoided_mass (T U : Finset ℕ) (n : ℕ) :
    ((T.card:ℝ)-n)*walk T n U ≤ ∑ p ∈ T, walk (T.erase p) n U := by
  cases n with
  | zero => simp [walk]
  | succ n =>
    have a := sum_le_sum (fun p i => walk_mark (T := T) (p := p) i n U)
    rw [sum_add_distrib,← mul_sum,← walk_step,sum_const,nsmul_eq_mul] at a
    rw [Nat.cast_succ]
    linarith only [a]

theorem walk_return (T : Finset ℕ) (n : ℕ) :
    (n+1:ℝ)*(T.card-n:ℝ)*walk T n ∅ ≤ walk T (n+2) ∅ := by
  rw [mul_assoc,walk_step T (n+1)]
  apply (mul_le_mul_of_nonneg_left (avoided_mass T ∅ n) (by positivity : 0 ≤ (n+1:ℝ))).trans
  rw [mul_sum]
  exact sum_le_sum fun _ a => walk_insert a n ∅

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {T U : Finset ℕ} {b : ℝ} {r : ℕ}

theorem return_pos (v : 2*r ≤ T.card) : 0 < walk T (2*r) ∅ := by
  induction r with
  | zero => simp [walk]
  | succ r ih =>
    rw [Nat.mul_succ] at v ⊢
    have e : 0 < (T.card:ℝ)-(2*r:ℕ) := sub_pos.mpr
      (by exact_mod_cast (show 2*r < T.card by omega))
    exact (mul_pos (mul_pos (by positivity) e) (ih (by omega))).trans_le (walk_return T (2*r))

theorem peak_two (p : 0 ≤ b) {n : ℕ} (h : (n+2:ℝ) ≤ b^2*(T.card-n:ℝ))
    (u : U.card = 0 ∨ 2 ≤ U.card)
    (f : ∀ V, walk T n V ≤ b^V.card * walk T n ∅) :
    walk T (n+2) U ≤ b^U.card * walk T (n+2) ∅ := by
  rcases u with u|u
  · rw [u,pow_zero,one_mul,card_eq_zero.mp u]
  by_cases e : walk T (n+2) U = 0
  · rw [e]; exact mul_nonneg (by positivity) (walk_pos _ _ _)
  have s := (walk_support e).1
  obtain ⟨i,a⟩ := card_pos.mp (show 0 < U.card by omega)
  have d := card_erase_of_mem a
  obtain ⟨j,g⟩ := card_pos.mp (show 0 < (U.erase i).card by omega)
  let V := (U.erase i).erase j
  have v : U.card = V.card+2 := by
    unfold V
    rw [card_erase_of_mem g,d]
    omega
  have z := walk_delete a (s a) (n+1)
  rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at z
  apply z.trans
  apply (mul_le_mul_of_nonneg_left
    ((walk_delete g (s ((erase_subset _ _) g)) n).trans
      (mul_le_mul_of_nonneg_left (f V) (by positivity))) (by positivity)).trans
  rw [v,pow_add]
  have y := (mul_le_mul_of_nonneg_left (walk_return T n) (show 0 ≤ b^V.card*b^2 by positivity))
  have k := mul_le_mul_of_nonneg_right h (show 0 ≤ (n+1:ℝ)*b^V.card*walk T n ∅ from
    mul_nonneg (by positivity) (walk_pos _ _ _))
  linarith only [k,y]

theorem walk_even_bound (p : 0 ≤ b) (h : ((2*r:ℕ):ℝ) ≤ b^2*(T.card-(2*r:ℕ):ℝ)) (U : Finset ℕ) :
    walk T (2*r) U ≤ b^U.card * walk T (2*r) ∅ := by
  induction r generalizing U with
  | zero =>
    by_cases u : U = ∅
    · simp [u]
    simp only [walk,ite_eq_right u,ite_true,mul_one]
    positivity
  | succ r ih =>
    rw [Nat.mul_succ,Nat.cast_add,Nat.cast_ofNat] at h
    rw [Nat.mul_succ]
    by_cases e : walk T (2*r+2) U = 0
    · rw [e];exact mul_nonneg (by positivity) (walk_pos _ _ _)
    have a := (walk_support e).2.2
    refine peak_two p (by linarith only [h,sq_nonneg b]) (by omega) (ih ?_)
    linarith only [h,sq_nonneg b]

theorem walk_odd_bound (p : 0 ≤ b) (h : ((2*r:ℕ):ℝ) ≤ b^2*(T.card-(2*r:ℕ):ℝ)) (U : Finset ℕ) :
    walk T (2*r+1) U ≤ ((2*r:ℕ)+1:ℝ)*b^(U.card-1) * walk T (2*r) ∅ := by
  by_cases e : walk T (2*r+1) U = 0
  · rw [e]; exact mul_nonneg (by positivity) (walk_pos _ _ _)
  obtain ⟨a,_,q⟩ := walk_support e
  obtain ⟨i,w⟩ := card_pos.mp (show 0 < U.card by omega)
  have z := walk_even_bound p h (U.erase i)
  rw [card_erase_of_mem w] at z
  rw [mul_assoc]
  exact (walk_delete w (a w) _).trans (mul_le_mul_of_nonneg_left z (by positivity))

theorem odd_empty (T : Finset ℕ) (r : ℕ) : walk T (2*r+1) ∅ = 0 := by
  by_contra e
  have i := (walk_support e).2.2
  rw [card_empty] at i
  omega

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {T U : Finset ℕ} {a v : ℕ → ℝ} {p : ℕ}

theorem prod_toggle (w : a p ^ 2 = 1) (U : Finset ℕ) :
    (∏ i ∈ U ∆ {p}, a i) = a p * ∏ i ∈ U, a i := by
  by_cases e : p ∈ U
  · rw [toggle_present e,← mul_prod_erase U _ e,← mul_assoc,← sq,w,one_mul]
  rw [toggle_absent e,prod_insert e]

theorem sum_toggle (h : p ∈ T) (f : Finset ℕ → ℝ) :
    (∑ U ∈ T.powerset, f (U ∆ {p})) = ∑ U ∈ T.powerset, f U := by
  have i (U : Finset ℕ) (u : U ∈ T.powerset) : U ∆ {p} ∈ T.powerset :=
    mem_powerset.mpr (symmDiff_subset_union.trans
      (union_subset (mem_powerset.mp u) (singleton_subset_iff.mpr h)))
  exact sum_nbij' (· ∆ {p}) (· ∆ {p}) i i
    (fun _ _ => symmDiff_symmDiff_cancel_right _ _)
    (fun _ _ => symmDiff_symmDiff_cancel_right _ _) (fun _ _ => rfl)

theorem walk_expand (w : ∀ p ∈ T, a p ^ 2 = 1) (n : ℕ) :
    (∑ p ∈ T, a p)^n = ∑ U ∈ T.powerset, walk T n U * ∏ p ∈ U, a p := by
  induction n with
  | zero => simp [walk,ite_mul]
  | succ n ih =>
    rw [pow_succ',ih,sum_mul]
    simp_rw [walk_step,sum_mul]
    rw [sum_comm (s := T.powerset)]
    refine sum_congr rfl fun p h => ?_
    rw [mul_sum,← sum_toggle h (fun U => a p * (walk T n U * ∏ j ∈ U, a j))]
    exact sum_congr rfl fun U _ => by
      rw [prod_toggle (w p h)]
      linear_combination (walk T n (U ∆ {p}) * ∏ j ∈ U, a j) * w p h

def agreement (T : Finset ℕ) (v : ℕ → ℝ) (x y : ℕ) :=
  ∑ p ∈ T, v p * corr columns x y p
def crossMoment (T A B : Finset ℕ) (v : ℕ → ℝ) (n : ℕ) :=
  ∑ x ∈ A, ∑ y ∈ B, agreement T v x y ^ n
def blockRead (A U : Finset ℕ) := ∑ x ∈ A, signal columns U x
def crossTerm (A B : Finset ℕ) (v : ℕ → ℝ) (U : Finset ℕ) :=
  (∏ p ∈ U, v p)*blockRead A U * blockRead B U

theorem cross_expand (w : ∀ p ∈ T, v p ^ 2 = 1) (n : ℕ) (A B : Finset ℕ) :
    crossMoment T A B v n =
      ∑ U ∈ T.powerset, walk T n U * crossTerm A B v U := by
  have e (x y : ℕ) : agreement T v x y ^ n =
      ∑ U ∈ T.powerset, walk T n U * ∏ p ∈ U, v p * corr columns x y p :=
    walk_expand (fun p h => by
      rw [mul_pow,w p h,corr_binary (cols_binary _) x y p h,one_mul]) n
  unfold crossMoment
  simp_rw [e]
  simp only [blockRead,crossTerm,mul_sum,sum_mul]
  rw [sum_comm (s := T.powerset)]
  rw [sum_comm (s := A)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm (s := A)]
  exact sum_congr rfl fun U _ => sum_congr rfl fun x _ => by
    simp only [signal,corr,prod_mul_distrib]
    ring

theorem cross_zero (A B : Finset ℕ) (v : ℕ → ℝ) :
    crossTerm A B v ∅ = (A.card:ℝ)*B.card := by
  simp [crossTerm,blockRead,signal]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X k j : ℕ} {A B T U P : Finset ℕ} {w v : ℕ → ℝ} {K C : ℝ} {H : Masks}

theorem read_square (x : 2 ≤ X) (o : Valid X k) (a : A ⊆ primes X)
    (s : U ⊆ testPrimes k 8) :
    blockRead A U ^ 2 = read (change (shade U)) A U ^ 2 := by
  have e : blockRead A U = orientation U * read (change (shade U)) A U := by
    rw [blockRead,read,mul_sum]
    exact sum_congr rfl fun q i => by rw [signal_columns x o (a i) s]; ring
  rw [e,mul_pow,← sq_abs (orientation U),orient_abs,one_pow,one_mul]

theorem BoundedGram.block (g : BoundedGram H P w K) (p : ∀ x ∈ P, 0 ≤ w x)
    (m : 0 ≤ K) (s : primes X ⊆ P) (h : ∀ q ∈ primes X, 1 ≤ w q) (a : A ⊆ primes X)
    (i : Bool) : ∑ U ∈ H, read (change i) A U ^ 2 ≤ K*A.card := by
  have j := gram_bessel p (a.trans s) (fun x u => h x (a u)) m g (change i)
  have t (q : ℕ) : change i q ^ 2 = 1 := by unfold change;split <;>norm_num
  rw [← sum_attach H (fun U => read (change i) A U ^ 2)]
  simp only [t,sum_const,nsmul_eq_mul,mul_one] at j
  exact j

theorem BoundedGram.mass (g : BoundedGram H P w K) (p : ∀ x ∈ P, 0 ≤ w x)
    (m : 0 ≤ K) (s : primes X ⊆ P) (h : ∀ q ∈ primes X, 1 ≤ w q) (a : A ⊆ primes X)
    (x : 2 ≤ X) (o : Valid X k) (u : ∀ U ∈ H, U ⊆ pool k) :
    ∑ U ∈ H, blockRead A U ^ 2 ≤ 2*K*A.card := by
  have q (U : Finset ℕ) (i : U ∈ H) : blockRead A U ^ 2 ≤
      read (change true) A U ^ 2 + read (change false) A U ^ 2 := by
    rw [read_square x o a (u _ i)]
    cases shade U
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · exact le_add_of_nonneg_right (sq_nonneg _)
  apply (sum_le_sum q).trans
  rw [sum_add_distrib]
  linarith only [g.block p m s h a true,g.block p m s h a false]

def levelMass (T A B : Finset ℕ) (v : ℕ → ℝ) (j : ℕ) :=
  ∑ U ∈ sections T j, |crossTerm A B v U|

theorem BoundedGram.cross (g : BoundedGram (sections (pool k) j) P w K)
    (p : ∀ x ∈ P, 0 ≤ w x) (m : 0 ≤ K) (s : primes X ⊆ P)
    (h : ∀ q ∈ primes X, 1 ≤ w q) (a : A ⊆ primes X) (b : B ⊆ primes X)
    (x : 2 ≤ X) (o : Valid X k) (u : ∀ p ∈ pool k, v p ^ 2 = 1) :
    levelMass (pool k) A B v j ≤ K*(A.card+B.card:ℝ) := by
  have w' (U : Finset ℕ) (i : U ∈ sections (pool k) j) := (mem_sections.mp i).1
  have t (U : Finset ℕ) (i : U ∈ sections (pool k) j) :
      2*|crossTerm A B v U| ≤ blockRead A U ^ 2 + blockRead B U ^ 2 := by
    have r : |∏ p ∈ U, v p| = 1 := by
      rw [abs_prod]
      refine prod_eq_one fun p y => ?_
      have z := u p (w' U i y)
      rw [← sq_abs] at z
      nlinarith [abs_nonneg (v p)]
    rw [crossTerm,abs_mul,abs_mul,r,one_mul]
    have z := sq_nonneg (|blockRead A U| - |blockRead B U|)
    rw [sub_sq,sq_abs,sq_abs] at z
    linarith only [z]
  have y := sum_le_sum t
  rw [← mul_sum,sum_add_distrib] at y
  unfold levelMass
  linarith only [y,g.mass p m s h a x o w',g.mass p m s h b x o w']

theorem Samples.middle_mass (s : Samples X k) (a : A ⊆ primes X) (b : B ⊆ primes X)
    (u : ∀ p ∈ pool k, v p ^ 2 = 1) :
    levelMass (pool k) A B v (upperCut X) ≤
      (500*(L X)^3*size X)*(A.card+B.card:ℝ) := by
  have g := s.gram s.single s.lengths.1.1
    (Subset.rfl : sections (pool k) (upperCut X) ⊆ sections (pool k) (cutoff (3*X)))
  have y : primes X ⊆ range (3*X) := fun _ h =>
    mem_range.mpr (lt_of_lt_of_le (row_lt_twice s.small h) (by omega))
  apply (g.cross (fun _ _ => zero_le_one) (by positivity) y (fun _ _ => le_rfl)
    a b s.small s.valid u).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  have p : 0 < L X := s.high.lp
  linarith only [mul_le_mul s.count (s.length_cost s.lengths.1) (by positivity)
    (by positivity),show 0 ≤ (L X)^3*size X by positivity]

theorem Samples.low_mass (s : Samples X k) (p : 0 < C) (g : Control X k (1/2) (1/4) C w)
    (a : A ⊆ primes X) (b : B ⊆ primes X) (u : ∀ p ∈ pool k, v p ^ 2 = 1) :
    levelMass (pool k) A B v (lowerCut X) ≤ (16*C+2)*size X*(A.card+B.card:ℝ) := by
  have y : primes X ⊆ Ico 0 (2*X) := fun _ i => mem_Ico.mpr ⟨Nat.zero_le _,row_lt_twice s.small i⟩
  exact (s.low_gram p g).cross (fun x _ => g.pos x) (by positivity) y g.cover a b s.small s.valid u

end
end GoldbachResearchTail.PF06.Balance
