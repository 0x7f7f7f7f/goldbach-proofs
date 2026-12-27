import Conjectures.TriangleLogSaving.Pf06Wide.Part20
import Conjectures.TriangleLogSaving.Pf06Wide.Part16

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X z k d m : ℕ} {c ρ : ℝ}

theorem unit_large : Tendsto unitAt atTop atTop := by
  have g := Real.tendsto_log_atTop.comp F_top
  refine (saving_top.atTop_mul_atTop₀ (g.atTop_mul_atTop₀ g)).congr' ?_
  exact Eventually.of_forall fun X => by
    simp only [Function.comp_apply,unitAt,F,L];ring

theorem draw_scale (h : c < 1/(log 2)^2) :
    ∃ ρ : ℝ, 0 < ρ ∧ c * log 2 + 3*ρ < 1/log 2 := by
  have a : 0 < log 2 := log_pos (by norm_num)
  have t : c*log 2 < 1/log 2 := (lt_div_iff₀ a).mpr (by
    rw [mul_assoc,← sq]; exact (lt_div_iff₀ (by positivity)).mp h)
  exact ⟨(1/log 2-c*log 2)/4,by linarith,by linarith⟩

theorem most_capacity (h : c < 1/(log 2)^2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℕ in atTop, ∃ z ∈ cuts X, ∀ t : ℝ, 0 ≤ t →
      ∀ d : ℕ, (d:ℝ) ≤ c * unitAt X →
        (failures X z (cols X t) d (exp (-ρ*unitAt X))).card * exp (ρ*unitAt X) ≤
          Fintype.card (Draw (cols X t) d) := by
  obtain ⟨ρ,p,w⟩ := draw_scale h
  refine ⟨ρ,p,?_⟩
  filter_upwards [critical_sparse w,size_economy] with X u s
  obtain ⟨z,j,v⟩ := median_cut X
  refine ⟨z,j,?_⟩
  intro t l d i
  rw [neg_mul]
  apply draw_tail s.2.1 v (u t l).2
  linarith only [mul_le_mul_of_nonneg_right i (log_pos (by norm_num : (1:ℝ)<2)).le]

def masksOf (f : Draw k d) : Masks := univ.image fun i => (f i).val

theorem preserve_draw (f : Draw k d) {q r : ℕ}
    (s : reportBits primeTable f q = reportBits primeTable f r) (U : Finset ℕ)
    (a : U ∈ masksOf f) : walsh (primeTable q) U = walsh (primeTable r) U := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp a
  have e : response primeTable q (f i).val = response primeTable r (f i).val := congrFun s i
  simp only [response,decide_eq_decide,walsh_parity] at e
  rw [walsh_parity,walsh_parity]
  split_ifs at * <;> first | rfl | norm_num at e

theorem project_match (f : Draw k d)
    (v : m ≤ cap (reportBits primeTable f) (primes X) z) :
    Separated X m z (masksOf f) := by
  obtain ⟨A,u,B,y,e,g,h⟩ := pair_at _ _ v
  obtain ⟨r,i,a⟩ := fiber_match h
  have p : A ⊆ primes X := u.trans (filter_subset _ _)
  have q : B ⊆ primes X := y.trans (filter_subset _ _)
  have eq : A.image r = B := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun t b => (a t b).1) (by rw [card_image_of_injOn i,g,e])
  refine ⟨A,mem_powersetCard.mpr ⟨p,e⟩,B,mem_powersetCard.mpr ⟨q,g⟩,
    fun _ b => (mem_filter.mp (u b)).2,fun _ b => lt_of_not_ge (mem_filter.mp (y b)).2,
    ?_,r,i,fun l b => ⟨(a l b).1,preserve_draw f (a l b).2⟩⟩
  intro U t
  rw [← eq,raw_eq,raw_eq,reading,reading,sum_image i]
  exact sum_congr rfl fun l b => preserve_draw f (a l b).2 U t

def missed (X z k d : ℕ) :=
  (univ : Finset (Draw k d)).filter fun f => ¬Separated X (quota X) z (masksOf f)

theorem missed_subset {η : ℝ} (y : η ≤ 1/2) (x : 4 ≤ L X) :
    missed X z k d ⊆ failures X z k d η := by
  intro f h
  have i : 0 < L X := by linarith
  have u : (quota X:ℝ)*L X ≤ size X :=
    (le_div_iff₀ i).mp (Nat.floor_le (by positivity))
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! e
  apply (mem_filter.mp h).2
  apply project_match
  have b : (quota X:ℝ) ≤ cap (reportBits primeTable f) (primes X) z := by
    linarith only [u,e,mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) (quota X)),
      mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (α := ℝ) (size X))]
  exact_mod_cast b

theorem most_quota (h : c < 1/(log 2)^2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∃ z ∈ cuts X, ∀ t : ℝ, 0 ≤ t →
      ∀ d : ℕ, (d:ℝ) ≤ c * unitAt X →
        (missed X z (cols X t) d).card * exp (ρ*unitAt X) ≤
          Fintype.card (Draw (cols X t) d) := by
  obtain ⟨ρ,p,v⟩ := most_capacity h
  have u := Real.tendsto_exp_atBot.comp (unit_large.const_mul_atTop_of_neg (neg_lt_zero.mpr p))
  refine ⟨ρ,p,?_⟩
  filter_upwards [v,eventually_quota,L_top.eventually (eventually_ge_atTop 4),
    u.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with X a b l q
  obtain ⟨z,i,v⟩ := a
  refine ⟨b.1,z,i,?_⟩
  intro t j d e
  have m : exp (-ρ*unitAt X) ≤ 1/2 := q.le
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (missed_subset m l))) (exp_pos _).le).trans (v t j d e)

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def layer (T : Finset ℕ) (a : ℕ → ℝ) (j : ℕ) :=
  ∑ U ∈ T.powersetCard j, ∏ p ∈ U, a p

def kraw (T : Finset ℕ) (a : ℕ → ℝ) (j : ℕ) := layer T a j / (T.card.choose j:ℝ)

variable {a : ℕ → ℝ} {p j : ℕ} {T : Finset ℕ}

theorem layer_zero (T : Finset ℕ) (a : ℕ → ℝ) : layer T a 0 = 1 := by
  simp [layer]

theorem layer_one (T : Finset ℕ) (a : ℕ → ℝ) : layer T a 1 = ∑ p ∈ T, a p := by
  simp [layer,powersetCard_one]

theorem layer_insert (a : ℕ → ℝ) (h : p ∉ T) (j : ℕ) :
    layer (insert p T) a (j+1) = layer T a (j+1) + a p * layer T a j := by
  have q {i : ℕ} {U : Finset ℕ} (e : U ∈ T.powersetCard i) : p ∉ U :=
    fun m => h ((mem_powersetCard.mp e).1 m)
  have d : Disjoint (T.powersetCard (j+1)) ((T.powersetCard j).image (insert p)) := by
    rw [disjoint_left]
    intro U u v
    obtain ⟨W,_,rfl⟩ := mem_image.mp v
    exact q u (mem_insert_self _ _)
  have i : Set.InjOn (insert p) (T.powersetCard j : Set (Finset ℕ)) := by
    intro U u V v e
    have z := congrArg (fun A : Finset ℕ => A.erase p) e
    simpa only [erase_insert (q u),erase_insert (q v)] using z
  rw [layer,powersetCard_succ_insert h,sum_union d,sum_image i,layer,layer,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun U u => prod_insert (q u))

theorem layer_step (w : ∀ p ∈ T, a p ^ 2 = 1) (j : ℕ) :
    (∑ p ∈ T, a p) * layer T a (j+1) =
      (j+2:ℝ)*layer T a (j+2) + ((T.card:ℝ)-j)*layer T a j := by
  induction T using Finset.induction_on generalizing j with
  | empty =>
    have e (v : ℕ) : layer ∅ a (v+1) = 0 := by
      rw [layer,powersetCard_eq_empty.mpr (by simp),sum_empty]
    cases j <;> simp [e,Nat.add_assoc]
  | @insert p T h ih =>
    have r := w _ (mem_insert_self _ _)
    have v := ih (fun y u => w y (mem_insert_of_mem u))
    rw [sum_insert h,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
    cases j with
    | zero =>
      rw [layer_insert a h 0,layer_insert a h 1,layer_zero,layer_zero,Nat.cast_zero]
      have e := v 0
      rw [layer_zero,Nat.cast_zero] at e
      linarith only [e,r,congrArg (a p * ·) (layer_one T a)]
    | succ j =>
      rw [layer_insert a h (j+1),layer_insert a h (j+2),layer_insert a h j,Nat.cast_succ]
      have q := v (j+1)
      rw [Nat.cast_add,Nat.cast_one] at q
      linarith only [q,congrArg (a p * ·) (v j),congrArg (· * layer T a (j+1)) r]

theorem kraw_to_layer (s : j ≤ T.card) (a : ℕ → ℝ) :
    (T.card.choose j:ℝ)*kraw T a j = layer T a j :=
  mul_div_cancel₀ _ (by exact_mod_cast (Nat.choose_pos s).ne')

theorem kraw_zero (T : Finset ℕ) (a : ℕ → ℝ) : kraw T a 0 = 1 := by
  simp [kraw,layer_zero]

theorem kraw_one (T : Finset ℕ) (a : ℕ → ℝ) :
    kraw T a 1 = (∑ p ∈ T, a p) / T.card := by simp [kraw,layer_one]

theorem bin_step {n j : ℕ} (v : j ≤ n) :
    (n.choose (j+1):ℝ)*(j+1:ℝ) = (n.choose j:ℝ)*((n:ℝ)-j) := by
  have b := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq n j)
  push_cast [Nat.cast_sub v] at b
  exact b

theorem kraw_step (w : ∀ p ∈ T, a p ^ 2 = 1) (s : j+2 ≤ T.card) :
    (∑ p ∈ T, a p) * kraw T a (j+1) =
      ((T.card:ℝ)-(j+1))*kraw T a (j+2) + (j+1:ℝ)*kraw T a j := by
  have t : j+1 ≤ T.card := by omega
  have u : j ≤ T.card := by omega
  have h := layer_step w j
  rw [← kraw_to_layer t,← kraw_to_layer s,← kraw_to_layer u] at h
  have q := bin_step t
  rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at q
  apply mul_left_cancel₀ (show (T.card.choose (j+1):ℝ) ≠ 0 by exact_mod_cast (Nat.choose_pos t).ne')
  linarith only [h,congrArg (· * kraw T a (j+2)) q,
    congrArg (· * kraw T a j) (bin_step u)]

theorem kraw_abs (w : ∀ p ∈ T, a p ^ 2 = 1) (j : ℕ) : |kraw T a j| ≤ 1 := by
  by_cases y : j ≤ T.card
  · have t : 0 < (T.card.choose j:ℝ) := by exact_mod_cast Nat.choose_pos y
    rw [kraw,abs_div,abs_of_pos t,div_le_one t]
    apply (abs_sum_le_sum_abs _ _).trans
    have e (U : Finset ℕ) (h : U ∈ T.powersetCard j) : |∏ p ∈ U, a p| = 1 := by
      rw [abs_prod]
      exact prod_eq_one fun p x => by
        have z := w _ ((mem_powersetCard.mp h).1 x)
        rw [← sq_abs] at z
        nlinarith [abs_nonneg (a p)]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul,card_powersetCard,mul_one]
  · simp [kraw,Nat.choose_eq_zero_of_lt (lt_of_not_ge y)]

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {a : ℕ → ℝ} {j d : ℕ} {T : Finset ℕ} {τ : ℝ}

theorem kraw_triangle (w : ∀ p ∈ T, a p ^ 2 = 1) (s : j+2 ≤ T.card) :
    abs (((T.card:ℝ)-(j+1))* |kraw T a (j+2)| - |∑ p ∈ T, a p| * |kraw T a (j+1)|) ≤
      (j+1:ℝ)* |kraw T a j| := by
  have t : 0 ≤ (T.card:ℝ)-(j+1) := sub_nonneg.mpr (by
    exact_mod_cast (show j+1 ≤ T.card by omega))
  have z := abs_abs_sub_abs_le_abs_sub
    (((T.card:ℝ)-(j+1))*kraw T a (j+2)) ((∑ p ∈ T, a p)*kraw T a (j+1))
  conv_rhs at z => rw [kraw_step w s,sub_add_cancel_left,abs_neg,abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ j+1)]
  rw [abs_mul,abs_mul,abs_of_nonneg t] at z
  exact z

theorem kraw_small (w : ∀ p ∈ T, a p ^ 2 = 1) (s : j ≤ T.card)
    (p : 0 < τ) (l : τ ≤ 1) (u : 4*(j:ℝ) ≤ τ^2*T.card)
    (e : |∑ i ∈ T, a i| ≤ τ*T.card) : |kraw T a j| ≤ (2*τ)^j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [kraw_zero]
  | one =>
    have n : (0:ℝ) < T.card := by exact_mod_cast s
    rw [kraw_one,pow_one,abs_div,abs_of_pos n,div_le_iff₀ n]
    linarith [abs_nonneg (∑ i ∈ T, a i)]
  | more j a₀ a₁ =>
    push_cast at u
    have g := a₀ (by omega) (by linarith)
    have h := a₁ (by omega) (by push_cast;linarith)
    have b := (abs_le.mp (kraw_triangle w s)).2
    have v := mul_le_mul e h (abs_nonneg _) (by positivity)
    have t := mul_le_mul_of_nonneg_left g (show 0 ≤ (j:ℝ)+1 by positivity)
    have y : 4*((j:ℝ)+1) ≤ T.card := by
      linarith [mul_le_mul_of_nonneg_right (show τ^2 ≤ 1 by nlinarith)
        (Nat.cast_nonneg (α := ℝ) T.card)]
    have z : 2*τ^2*T.card + ((j:ℝ)+1) ≤ ((T.card:ℝ)-(j+1))*(2*τ)^2 := by
      linarith only [u,mul_le_mul_of_nonneg_left y (sq_nonneg τ)]
    apply le_of_mul_le_mul_left _ (show 0 < (T.card:ℝ)-(j+1) by
      have : (0:ℝ) ≤ j := by positivity
      linarith)
    rw [pow_add]
    rw [pow_succ] at v
    linarith only [b,v,t,mul_le_mul_of_nonneg_right z (show 0 ≤ (2*τ)^j by positivity)]

theorem kraw_raise (w : ∀ p ∈ T, a p ^ 2 = 1) (s : j+1 ≤ T.card)
    (p : 0 < τ) (u : 4*((j:ℝ)+1) ≤ τ^2*T.card)
    (e : τ*T.card ≤ |∑ i ∈ T, a i|) : τ/2 * |kraw T a j| ≤ |kraw T a (j+1)| := by
  induction j with
  | zero =>
    have n : (0:ℝ) < T.card := by exact_mod_cast s
    rw [kraw_zero,abs_one,kraw_one,abs_div,abs_of_pos n,le_div_iff₀ n]
    linarith [mul_pos p n]
  | succ j ih =>
    rw [Nat.cast_succ] at u
    have n : (0:ℝ) < T.card := by exact_mod_cast (show 0 < T.card by omega)
    have h := ih (by omega) (by linarith)
    have m : ((j:ℝ)+1)* |kraw T a j| ≤ τ/2*T.card * |kraw T a (j+1)| := by
      have q := mul_le_mul_of_nonneg_right
        (show 4*((j:ℝ)+1) ≤ τ^2*T.card by linarith) (abs_nonneg (kraw T a j))
      have t := mul_le_mul_of_nonneg_left h (show 0 ≤ τ*T.card by positivity)
      linarith only [q,t]
    apply le_of_mul_le_mul_left _ n
    have r := (abs_le.mp (kraw_triangle w s)).1
    have b := mul_le_mul_of_nonneg_right e (abs_nonneg (kraw T a (j+1)))
    have c : 0 ≤ ((j:ℝ)+1) * |kraw T a (j+2)| := by positivity
    linarith only [m,r,b,c]

theorem kraw_large (w : ∀ p ∈ T, a p ^ 2 = 1) (s : j ≤ T.card)
    (p : 0 < τ) (u : 4*(j:ℝ) ≤ τ^2*T.card)
    (e : τ*T.card ≤ |∑ i ∈ T, a i|) : (τ/2)^j ≤ |kraw T a j| := by
  induction j with
  | zero => simp [kraw_zero]
  | succ j ih =>
    rw [Nat.cast_succ] at u
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih (by omega) (by linarith)) (by positivity)).trans
      (kraw_raise w s p u e)

theorem kraw_control {r : ℕ} (w : ∀ p ∈ T, a p ^ 2 = 1) (s : j ≤ T.card) (m : r ≤ T.card)
    (p : 0 < τ) (l : τ ≤ 1) (u : 4*(j:ℝ) ≤ τ^2*T.card) (v : 4*(r:ℝ) ≤ τ^2*T.card) :
    |kraw T a j| ≤ (2*τ)^j + ((2/τ)^r)^2*kraw T a r^2 := by
  rcases le_total |∑ i ∈ T, a i| (τ*T.card) with c|c
  · exact (kraw_small w s p l u c).trans (le_add_of_nonneg_right (by positivity))
  have h := mul_le_mul_of_nonneg_left (kraw_large w m p v c) (show 0 ≤ (2/τ)^r by positivity)
  rw [← mul_pow,show 2/τ*(τ/2) = 1 by field_simp,one_pow] at h
  have z := pow_le_pow_left₀ zero_le_one h 2
  rw [one_pow,mul_pow,sq_abs] at z
  exact (kraw_abs w j).trans (z.trans (le_add_of_nonneg_left (by positivity)))

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def sliced (T : Finset ℕ) (f : Finset ℕ → ℝ) (j : ℕ) := ∑ U ∈ T.powersetCard j, f U
def weightAt (n d j : ℕ) : ℝ := d.choose j / (n.choose j:ℝ)

variable {j d n : ℕ} {T : Finset ℕ}

theorem slice_count (f : Finset ℕ → ℝ) (h : j ≤ d) :
    (∑ W ∈ T.powersetCard d, sliced W f j) =
      ((T.card-j).choose (d-j):ℝ) * sliced T f j := by
  have i (W : Finset ℕ) (u : W ∈ T.powersetCard d) :
      W.powersetCard j = (T.powersetCard j).filter (· ⊆ W) := by
    ext V
    simp only [mem_powersetCard,mem_filter]
    exact ⟨fun v => ⟨⟨v.1.trans (mem_powersetCard.mp u).1,v.2⟩,v.1⟩,
      fun v => ⟨v.2,v.1.2⟩⟩
  unfold sliced
  rw [sum_congr rfl (fun W u => by rw [i W u,sum_filter] :
    ∀ W ∈ T.powersetCard d, (∑ U ∈ W.powersetCard j, f U) =
      ∑ U ∈ T.powersetCard j, if U ⊆ W then f U else 0),sum_comm,mul_sum]
  refine sum_congr rfl fun V v => ?_
  obtain ⟨x,e⟩ := mem_powersetCard.mp v
  rw [← sum_filter,sum_const,nsmul_eq_mul,card_filter_powersetCard_subset _ _ _ x
    (e.le.trans h),e]

theorem weight_identity (h : j ≤ d) (e : d ≤ n) :
    (n.choose d:ℝ) * weightAt n d j = (n-j).choose (d-j) := by
  have t : 0 < (n.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (h.trans e)
  rw [weightAt,← mul_div_assoc,div_eq_iff t.ne',mul_comm _ (n.choose j:ℝ)]
  exact_mod_cast Nat.choose_mul h

theorem weight_cap (h : j ≤ d) (e : d ≤ n) (p : 0 < n) :
    weightAt n d j ≤ ((d:ℝ)/n)^j := by
  have t : 0 < (n.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (h.trans e)
  have a : (0:ℝ) < n := by positivity
  have b : (d:ℝ) ≤ n := by exact_mod_cast e
  rw [weightAt,div_le_iff₀ t]
  induction j with
  | zero => simp
  | succ j ih =>
    have m : j ≤ d := by omega
    have l : j ≤ n := m.trans e
    have u := ih m (by exact_mod_cast Nat.choose_pos l)
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
    rw [bin_step m,mul_assoc _ _ ((j:ℝ)+1),bin_step l,pow_succ]
    apply (mul_le_mul_of_nonneg_right u (sub_nonneg.mpr (by exact_mod_cast m))).trans
    have y : (d:ℝ)-j ≤ (d/n)*((n:ℝ)-j) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ a]
      linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) j)]
    exact (mul_le_mul_of_nonneg_left y (by positivity :
      0 ≤ ((d:ℝ)/n)^j*(n.choose j:ℝ))).trans_eq (by ring)

theorem slice_expansion (f : Finset ℕ → ℝ) (e : d ≤ T.card) :
    (∑ W ∈ T.powersetCard d, ∑ U ∈ W.powerset, f U) =
      (T.card.choose d:ℝ) *
        ∑ j ∈ range (d+1), weightAt T.card d j * sliced T f j := by
  have u (W : Finset ℕ) (m : W ∈ T.powersetCard d) :
      (∑ U ∈ W.powerset, f U) = ∑ j ∈ range (d+1), sliced W f j := by
    rw [sum_powerset,(mem_powersetCard.mp m).2];rfl
  rw [sum_congr rfl u,sum_comm,mul_sum]
  refine sum_congr rfl fun i h => ?_
  have l : i ≤ d := Nat.le_of_lt_succ (mem_range.mp h)
  rw [slice_count f l,← mul_assoc,weight_identity l e]

def energyLayer (b : Signs) (T A : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) :=
  sliced T (fun U => (coefficient b A w U)^2) j

def corr (b : Signs) (x y p : ℕ) := b p x * b p y

theorem corr_binary {b : Signs} (a : Binary b T) (x y : ℕ) :
    ∀ p ∈ T, corr b x y p ^ 2 = 1 := by
  intro p u
  rcases a p u x with i|i <;> rcases a p u y with l|l <;> norm_num [corr,i,l]

theorem layer_pairs (b : Signs) (T A : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) :
    energyLayer b T A w j =
      ∑ x ∈ A, ∑ y ∈ A, w x * w y * layer T (corr b x y) j := by
  simp only [energyLayer,sliced,coefficient,sq,sum_mul_sum,layer]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun U _ => ?_
  rw [signal,signal,show (∏ p ∈ U, corr b x y p) = (∏ p ∈ U, b p x) * (∏ p ∈ U, b p y)
    from prod_mul_distrib]
  ring

theorem layer_average (b : Signs) (A : Finset ℕ) (w : ℕ → ℝ)
    (_h : j ≤ d) (_e : d ≤ T.card) :
    weightAt T.card d j * energyLayer b T A w j =
      (d.choose j:ℝ) * ∑ x ∈ A, ∑ y ∈ A, w x * w y * kraw T (corr b x y) j := by
  rw [layer_pairs]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [weightAt,kraw]; ring

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def momentPair (b : Signs) (T A : Finset ℕ) (r : ℕ) :=
  ∑ x ∈ A, ∑ y ∈ A, kraw T (corr b x y) r ^ 2

def totalLayer (b : Signs) (T A : Finset ℕ) (w : ℕ → ℝ) (h : ℕ) :=
  ∑ U ∈ sections T h, (coefficient b A w U)^2

variable {a : ℕ → ℝ} {T A : Finset ℕ} {b : Signs} {τ : ℝ} {j r d : ℕ}

theorem moment_nonneg (b : Signs) (T A : Finset ℕ) (r : ℕ) :
    0 ≤ momentPair b T A r := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem energy_nonneg (b : Signs) (T A : Finset ℕ) (a : ℕ → ℝ) (j : ℕ) :
    0 ≤ energyLayer b T A a j := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_zero (b : Signs) (T A : Finset ℕ) (a : ℕ → ℝ) :
    energyLayer b T A a 0 = (∑ q ∈ A, a q)^2 := by
  simp [energyLayer,sliced,coefficient,signal]

theorem total_partial (b : Signs) (A : Finset ℕ) (a : ℕ → ℝ) (h : ℕ) (e : d ≤ T.card) :
    (∑ j ∈ range (d+1), if j ≤ h then energyLayer b T A a j else 0) ≤
      totalLayer b T A a h := by
  rw [totalLayer,sections,sum_filter,sum_powerset]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ e)) fun i _ _ => sum_nonneg fun U _ => by
      split <;> positivity)
  refine sum_le_sum fun i _ => ?_
  rw [energyLayer,sliced,ite_sum_zero]
  exact sum_le_sum fun U u => by rw [(mem_powersetCard.mp u).2]

theorem weight_tail (t : Binary b T) (w : ∀ x ∈ A, |a x| = 1)
    (h : j ≤ d) (e : d ≤ T.card) (m : r ≤ T.card) (p : 0 < τ) (l : τ ≤ 1)
    (u : 4*(d:ℝ) ≤ τ^2*T.card) (v : 4*(r:ℝ) ≤ τ^2*T.card) :
    weightAt T.card d j * energyLayer b T A a j ≤
      (d.choose j:ℝ) * ((2*τ)^j * (A.card:ℝ)^2 + ((2/τ)^r)^2 * momentPair b T A r) := by
  rw [layer_average _ _ _ h e]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have z : 4*(j:ℝ) ≤ τ^2*T.card :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num : (0:ℝ) ≤ 4)).trans u
  have f (x : ℕ) (i : x ∈ A) (y : ℕ) (o : y ∈ A) :
      a x * a y * kraw T (corr b x y) j ≤
        (2*τ)^j + ((2/τ)^r)^2*kraw T (corr b x y) r^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,w x i,w y o,one_mul,one_mul]
    exact kraw_control (corr_binary t x y) (h.trans e) m p l z v
  apply (sum_le_sum fun x i => sum_le_sum fun y o => f x i y o).trans
  simp only [momentPair,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem binomial_mass (d : ℕ) (x : ℝ) :
    (∑ j ∈ range (d+1), (d.choose j:ℝ)*x^j) = (1+x)^d := by
  rw [add_comm 1 x,add_pow]
  exact sum_congr rfl fun j _ => by rw [one_pow,mul_one,mul_comm]

theorem layer_budget (t : Binary b T) (w : ∀ x ∈ A, |a x| = 1)
    (h : j ≤ d) (e : d ≤ T.card) (m : r ≤ T.card) (p : 0 < τ) (l : τ ≤ 1)
    (u : 4*(d:ℝ) ≤ τ^2*T.card) (v : 4*(r:ℝ) ≤ τ^2*T.card)
    (n : 0 < T.card) (H B : ℕ) :
    weightAt T.card d j * energyLayer b T A a j ≤
      (if j = 0 then (∑ q ∈ A, a q)^2 else 0) +
      ((d:ℝ)/T.card)*(if j ≤ B then energyLayer b T A a j else 0) +
      ((d:ℝ)/T.card)^B*(if j ≤ H then energyLayer b T A a j else 0) +
      (d.choose j:ℝ)*(4*τ)^j*((A.card:ℝ)^2 / 2^H) +
      (d.choose j:ℝ)*((2/τ)^r)^2 * momentPair b T A r := by
  have f := energy_nonneg b T A a j
  have g := moment_nonneg b T A r
  have q : 0 ≤ (d:ℝ)/T.card := by positivity
  have b' : (d:ℝ)/T.card ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast e)
  by_cases x : j = 0
  · subst j
    rw [ite_eq_left rfl,energy_zero]
    simp only [weightAt,Nat.choose_zero_right,Nat.cast_one,div_one,one_mul,Nat.zero_le,ite_true]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (by positivity)) (by positivity)) (by positivity)) (by positivity)
  rw [ite_eq_right x,zero_add]
  by_cases y : j ≤ B
  · rw [ite_eq_left y]
    have z : weightAt T.card d j ≤ (d:ℝ)/T.card := by
      simpa using (weight_cap h e n).trans (pow_le_pow_of_le_one q b' (show 1 ≤ j by omega))
    apply (mul_le_mul_of_nonneg_right z f).trans
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity))
      (by positivity)) (by positivity)
  rw [ite_eq_right y,mul_zero,zero_add]
  by_cases z : j ≤ H
  · rw [ite_eq_left z]
    have s := (weight_cap h e n).trans (pow_le_pow_of_le_one q b' (show B ≤ j by omega))
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right s f)
      (by positivity)) (by positivity)
  rw [ite_eq_right z,mul_zero,zero_add]
  apply (weight_tail t w h e m p l u v).trans
  rw [mul_add,← mul_assoc _ _ (momentPair _ _ _ _)]
  apply add_le_add_left
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have s := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show H ≤ j by omega)
  rw [show 4*τ = 2*τ*2 by ring,mul_pow (2*τ) 2]
  linarith only [mul_le_mul_of_nonneg_left s
    (show 0 ≤ (d.choose j:ℝ)*(2*τ)^j*(A.card:ℝ)^2 by positivity)]

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def shape (b : Signs) (W : Finset ℕ) (x : ℕ) : ↥W.powerset :=
  ⟨label b W x,label_mem b W x⟩

def budgetSum (b : Signs) (T A : Finset ℕ) (a : ℕ → ℝ) (d r H B : ℕ) (τ : ℝ) :=
  (∑ q ∈ A, a q)^2 + (d/T.card:ℝ)*totalLayer b T A a B +
    (d/T.card:ℝ)^B*totalLayer b T A a H +
    (1+4*τ)^d*((A.card:ℝ)^2 / 2^H) +
    (2:ℝ)^d*((2/τ)^r)^2 * momentPair b T A r

variable {a : ℕ → ℝ} {T A : Finset ℕ} {b : Signs} {τ : ℝ} {r d : ℕ}

theorem sum_layer_budget (t : Binary b T) (w : ∀ x ∈ A, |a x| = 1)
    (e : d ≤ T.card) (m : r ≤ T.card) (p : 0 < τ) (l : τ ≤ 1)
    (u : 4*(d:ℝ) ≤ τ^2*T.card) (v : 4*(r:ℝ) ≤ τ^2*T.card)
    (n : 0 < T.card) (H B : ℕ) :
    (∑ j ∈ range (d+1), weightAt T.card d j * energyLayer b T A a j) ≤
      budgetSum b T A a d r H B τ := by
  have q : (∑ j ∈ range (d+1), (d.choose j:ℝ)) = 2^d := by
    simpa only [one_pow,mul_one,one_add_one_eq_two] using binomial_mass d 1
  have z (j : ℕ) (i : j ∈ range (d+1)) :=
    layer_budget t w (Nat.le_of_lt_succ (mem_range.mp i)) e m p l u v n H B
  apply (sum_le_sum z).trans
  simp only [sum_add_distrib,sum_ite_eq',mem_range,Nat.zero_lt_succ,ite_true,← mul_sum,← sum_mul]
  rw [q,binomial_mass,budgetSum]
  exact add_le_add_left (add_le_add_left (add_le_add
    (add_le_add_right (mul_le_mul_of_nonneg_left (total_partial b A a B e) (by positivity)) _)
    (mul_le_mul_of_nonneg_left (total_partial b A a H e) (by positivity))) _) _

theorem label_imbalance {W : Finset ℕ} (t : Binary b W) (A : Finset ℕ) (z : ℕ) :
    imbalance (shape b W) A z ^ 2 ≤ ∑ U ∈ W.powerset, coefficient b A (side z) U ^ 2 := by
  rw [parseval t]
  have v := imbalance_bound (shape b W) A z
  rw [Fintype.card_coe,card_powerset,Nat.cast_pow,Nat.cast_ofNat] at v
  apply v.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← sum_attach W.powerset (fun V => cellMass b W A (side z) V ^ 2)]
  refine sum_le_sum fun V _ => le_of_eq ?_
  simp only [GroupMass.group,shape,cellMass,Subtype.ext_iff]

theorem column_budget (t : Binary b T) (A : Finset ℕ) (z : ℕ)
    (e : d ≤ T.card) (m : r ≤ T.card) (p : 0 < τ) (l : τ ≤ 1)
    (u : 4*(d:ℝ) ≤ τ^2*T.card) (v : 4*(r:ℝ) ≤ τ^2*T.card)
    (n : 0 < T.card) (H B : ℕ) :
    (∑ W ∈ T.powersetCard d, imbalance (shape b W) A z ^ 2) ≤
      (T.card.choose d:ℝ)*budgetSum b T A (side z) d r H B τ := by
  have w (q : ℕ) (_ : q ∈ A) : |side z q| = 1 := by unfold side;split <;> norm_num
  have s (W : Finset ℕ) (h : W ∈ T.powersetCard d) := label_imbalance (b := b) (W := W)
    (fun q j => t q ((mem_powersetCard.mp h).1 j)) A z
  apply (sum_le_sum s).trans
  rw [slice_expansion _ e]
  exact mul_le_mul_of_nonneg_left (sum_layer_budget t w e m p l u v n H B) (Nat.cast_nonneg _)

end
end GoldbachResearchWide.PF06.Balance

namespace GoldbachResearchWide.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def columns : Signs := fun p q => if jacobiSym (p:ℤ) q = -1 then -1 else 1
def change (i : Bool) (q : ℕ) : ℝ := if (i && decide (q % 4 = 3)) then -1 else 1
def alter (f : ℕ → ℝ) (i : Bool) (q : ℕ) := f q * change i q
def shade (U : Finset ℕ) := decide (polarity U = -1)

variable {X k p q r : ℕ} {T U : Finset ℕ}

theorem cols_binary (T : Finset ℕ) : Binary columns T := by
  intro p _ q
  unfold columns
  split <;> simp

theorem columns_eq (u : q ∈ primes X) (a : p.Prime) (y : p ≤ X) :
    columns p q = jacobiSym (p:ℤ) q := by
  rcases prime_sign u a y with e|e <;> norm_num [columns,e]

theorem signal_columns (x : 2 ≤ X) (o : Valid X k)
    (u : q ∈ primes X) (s : U ⊆ testPrimes k 8) :
    signal columns U q = orientation U * change (shade U) q * signAt U q := by
  have e (p : ℕ) (b : p ∈ U) := test_info (dvd_refl 8) o (s b)
  rw [signal,prod_congr rfl (fun p b => columns_eq u (e p b).1 (e p b).2.2)]
  exact odd_identity x o u s

theorem coefficient_columns (x : 2 ≤ X) (o : Valid X k)
    (s : U ⊆ testPrimes k 8) (f : ℕ → ℝ) :
    coefficient columns (primes X) f U ^ 2 =
      read (alter f (shade U)) (primes X) U ^ 2 := by
  have h : coefficient columns (primes X) f U =
      orientation U * read (alter f (shade U)) (primes X) U := by
    rw [coefficient,read,mul_sum]
    refine sum_congr rfl fun q u => ?_
    rw [signal_columns x o u s,alter];ring
  rw [h,mul_pow,← sq_abs (orientation U),orient_abs,one_pow,one_mul]

theorem norm_alter (X : ℕ) (z : ℕ) (i : Bool) :
    (∑ q ∈ primes X, alter (side z) i q ^ 2) = size X := by
  have t (q : ℕ) : alter (side z) i q ^ 2 = 1 := by
    unfold alter side change
    split_ifs <;> norm_num
  simp [t,size]

theorem local_product {d : ℕ} (a : p.Prime) (h : 2 < p) (e : Odd d)
    (c : jacobiSym (p:ℤ) d = 1 ∨ jacobiSym (p:ℤ) d = -1) :
    (jacobiSym (p:ℤ) d:ℝ) = (jacobiSym (-1) p:ℝ) *
      (if d % 4 = 3 then unitFlip p else 1) * shifted 0 p d := by
  have po := Nat.odd_iff.mp (a.odd_of_ne_two h.ne')
  rw [← jacobiSym.quadratic_reciprocity_if po (Nat.odd_iff.mp e)] at c ⊢
  simp only [shifted,Pi.zero_apply,zero_sub,rootBit,neg_root_cast a,
    show -(d:ℤ) = (-1:ℤ)*d by ring,jacobiSym.mul_left,unitFlip]
  have b : jacobiSym (d:ℤ) p = 1 ∨ jacobiSym (d:ℤ) p = -1 := by split at c <;> omega
  rcases jacobiSym.eq_one_or_neg_one (a := -1) (b := p) (by simp) with g|g <;>
    rcases b with j|j <;> by_cases i : p % 4 = 3 <;> by_cases f : d % 4 = 3 <;> norm_num [i,j,g,f]

def twistCoeff (i : Bool) (U : Finset ℕ) :=
  ∏ p ∈ U, ((jacobiSym (-1) p:ℝ) * (if i then unitFlip p else 1))

theorem twistCoeff_abs (i : Bool) (U : Finset ℕ) : |twistCoeff i U| = 1 := by
  rw [twistCoeff,abs_prod]
  refine prod_eq_one fun p _ => ?_
  rcases jacobiSym.eq_one_or_neg_one (a := -1) (b := p) (by simp) with h|h <;>
    unfold unitFlip <;> split_ifs <;> norm_num [h]

theorem corr_prod (x : 2 ≤ X) (o : Valid X k) (u : q ∈ primes X) (v : r ∈ primes X)
    (s : U ⊆ testPrimes k 8) :
    (∏ p ∈ U, corr columns q r p) = twistCoeff (decide (q*r % 4 = 3)) U * signAt U (q*r) := by
  have a : Odd q := (mem_filter.mp u).2.odd_of_ne_two (by
    have := (mem_Ioc.mp (mem_filter.mp u).1).1; omega)
  have b : Odd r := (mem_filter.mp v).2.odd_of_ne_two (by
    have := (mem_Ioc.mp (mem_filter.mp v).1).1; omega)
  rw [twistCoeff,signAt,signal,← prod_mul_distrib]
  refine prod_congr rfl fun p y => ?_
  obtain ⟨g,d,l⟩ := test_info (dvd_refl 8) o (s y)
  let : NeZero q := ⟨(mem_filter.mp u).2.ne_zero⟩
  let : NeZero r := ⟨(mem_filter.mp v).2.ne_zero⟩
  have z : jacobiSym (p:ℤ) (q*r) = 1 ∨ jacobiSym (p:ℤ) (q*r) = -1 := by
    rw [jacobiSym.mul_right]
    rcases prime_sign u g l with h|h <;> rcases prime_sign v g l with i|i <;> norm_num [h,i]
  simp only [corr,columns_eq u g l,columns_eq v g l,← Int.cast_mul,
    ← jacobiSym.mul_right,decide_eq_true_eq]
  exact local_product g d (a.mul b) z

theorem layer_prime_pair (x : 2 ≤ X) (o : Valid X k) (u : q ∈ primes X) (v : r ∈ primes X)
    (s : T ⊆ testPrimes k 8) (j : ℕ) :
    layer T (corr columns q r) j = synthesis (fun i : ↥(T.powersetCard j) => i.val)
      (fun i => twistCoeff (decide (q*r % 4 = 3)) i.val) (q*r) := by
  rw [layer,synthesis,← sum_attach (T.powersetCard j) (fun U => ∏ p ∈ U, corr columns q r p)]
  refine sum_congr rfl fun i _ => ?_
  exact corr_prod x o u v ((mem_powersetCard.mp i.property).1.trans s)

end
end GoldbachResearchWide.PF06.Balance
