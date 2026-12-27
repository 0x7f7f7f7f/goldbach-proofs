import Conjectures.TriangleLogSaving.Pf06Tail.Part43

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {Q : Finset ℕ} {h K z t X : ℕ}

theorem lo_of_rank (u : (lo Q z).card ≤ (lo Q t).card) : lo Q z ⊆ lo Q t := by
  have l (i j : ℕ) (a : i ≤ j) : lo Q i ⊆ lo Q j :=
    fun _ b => mem_filter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp b).2.trans a⟩
  rcases le_total z t with v|v
  · exact l _ _ v
  exact (eq_of_subset_of_card_le (l _ _ v) u).symm.subset

theorem hi_of_rank (u : (lo Q z).card ≤ (lo Q t).card) : hi Q t ⊆ hi Q z := by
  intro q i
  obtain ⟨a,b⟩ := mem_filter.mp i
  exact mem_filter.mpr ⟨a,fun c => b (mem_filter.mp (lo_of_rank u (mem_filter.mpr ⟨a,c⟩))).2⟩

def bridge (Q : Finset ℕ) (z t : ℕ) :=
  (lo Q t ×ˢ hi Q z).filter fun e => e.1 ≠ e.2

theorem bridge_links (Q : Finset ℕ) (z t : ℕ) : bridge Q z t ⊆ links Q := by
  intro e i
  obtain ⟨a,c⟩ := mem_filter.mp i
  obtain ⟨l,r⟩ := mem_product.mp a
  exact mem_links.mpr ⟨(mem_filter.mp l).1,(mem_filter.mp r).1,c⟩

theorem bridge_size (a : (lo Q t).card ≤ (lo Q z).card + h) :
    4*(bridge Q z t).card ≤ Q.card^2 + 4*Q.card*h := by
  have v : (bridge Q z t).card ≤ (lo Q t).card * (hi Q z).card :=
    (card_filter_le _ _).trans_eq (card_product _ _)
  have c := split_card Q z
  have y := Nat.mul_le_mul_right (hi Q z).card a
  have u := Nat.mul_le_mul_right h (show (hi Q z).card ≤ Q.card by omega)
  rw [← c] at u ⊢
  have m (i j : ℕ) : 4*i*j ≤ (i+j)^2 := by
    exact_mod_cast (show 4*(i:ℝ)*j ≤ ((i:ℝ)+j)^2 by nlinarith [sq_nonneg ((i:ℝ)-j)])
  linarith only [m (lo Q z).card (hi Q z).card,v,y,u]

structure Cover (Q : Finset ℕ) (h K : ℕ) (E : ℕ → Edges) : Prop where
  sub : ∀ i ∈ range K, E i ⊆ links Q
  size : ∀ i ∈ range K, 4*(E i).card ≤ Q.card^2 + 4*Q.card*h
  hit : ∀ z : ℕ, ∃ i ∈ range K, lo Q z ×ˢ hi Q z ⊆ E i

theorem cover_exists (a : Q ⊆ primes X) (p : 0 < h) (s : Q.card < K*h) :
    ∃ E : ℕ → Edges, Cover Q h K E := by
  choose Z v j using fun i : ℕ => at_rank a (min_le_right (i*h) Q.card)
  refine ⟨fun i => bridge Q (Z i) (Z (i+1)),?_⟩
  constructor
  · exact fun _ _ => bridge_links _ _ _
  · intro i _
    apply bridge_size
    rw [j,j,add_mul,one_mul]
    omega
  · intro z
    let r := (lo Q z).card
    have l : r ≤ Q.card := card_le_card (filter_subset _ _)
    have t := Nat.div_mul_le_self r h
    have e := (j (r/h)).le.trans ((min_le_left _ _).trans t)
    have u : r ≤ (lo Q (Z (r/h+1))).card := by
      rw [j,add_mul,one_mul,mul_comm]
      have := Nat.mod_lt r p
      have := Nat.div_add_mod r h
      omega
    refine ⟨r/h,mem_range.mpr ((Nat.div_lt_iff_lt_mul p).mpr (l.trans_lt s)),?_⟩
    intro g m
    obtain ⟨b,c⟩ := mem_product.mp m
    exact mem_filter.mpr ⟨mem_product.mpr ⟨lo_of_rank u b,hi_of_rank e c⟩,
      fun i => disjoint_left.mp (cut_disjoint _ _) b (i.symm ▸ c)⟩

variable {T P I : Finset ℕ} {d : ℕ} {E : ℕ → Edges}

theorem Cover.upper (a : Q ⊆ P) (j : I.Nonempty) (v : Cover Q h K E) (f : Trial T d) :
    4*(2:ℝ)^d * peak (row (columnTable f) d) P I - (P.card:ℝ)^2 ≤
      4*(2:ℝ)^d*(P \ Q).card + 4*P.card*(h:ℝ) + 4*∑ i ∈ range K, |directError (E i) f| := by
  let g := row (columnTable f) d
  obtain ⟨z,_,e⟩ := exists_mem_eq_sup I j (cap g P)
  obtain ⟨i,t,u⟩ := v.hit z
  have b : cap g Q z ≤ retained g (E i) := by
    apply (cap_le_edges _ _ _).trans
    rw [← retained_product]
    exact card_le_card (filter_subset_filter _ u)
  have y : (peak g P I:ℝ) ≤ retained g (E i) + ((P \ Q).card:ℝ) := by
    unfold peak
    rw [e]
    exact_mod_cast (cap_delete g a z).trans (Nat.add_le_add_right b _)
  have x : 4*((E i).card:ℝ) ≤ (P.card:ℝ)^2+4*P.card*(h:ℝ) := by
    have n : 4*(E i).card ≤ P.card^2+4*P.card*h :=
      (v.size i t).trans (by have := card_le_card a;gcongr)
    exact_mod_cast n
  have r : directError (E i) f ≤ ∑ i ∈ range K, |directError (E i) f| :=
    (le_abs_self _).trans (single_le_sum (f := fun i => |directError (E i) f|)
      (fun _ _ => abs_nonneg _) t)
  unfold directError at r ⊢
  unfold g at y
  linarith only [x,r,mul_le_mul_of_nonneg_left y (show (0:ℝ) ≤ 2^d by positivity)]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {T P Q I : Finset ℕ} {E : ℕ → Edges} {h K d z X : ℕ}

def singletons (k : ℕ) : Draw k k := fun j =>
  ⟨{j.val},mem_powerset.mpr (singleton_subset_iff.mpr (mem_range.mpr j.isLt))⟩

theorem singleton_table (b : Table) (d : ℕ) : reportBits b (singletons d) = row b d := by
  funext q i
  simp only [singletons,reportBits,row,response,walsh,prod_singleton,sgn]
  cases b q i <;> decide

def trialPeakError (P I : Finset ℕ) (f : Trial T d) :=
  |4*(2:ℝ)^d*peak (row (columnTable f) d) P I - (P.card:ℝ)^2|

def medianFee (Q : Finset ℕ) (z : ℕ) (f : Trial T d) :=
  (2:ℝ)^d * extra (row (columnTable f) d) (lo Q z) (hi Q z)

def coarseCost (P Q : Finset ℕ) (h d : ℕ) :=
  4*(2:ℝ)^d*(P \ Q).card + 4*P.card*(h:ℝ) + 2*P.card*((P \ Q).card:ℝ) + 1

theorem trial_lower (a : Q ⊆ P) (j : z ∈ I) (m : (lo Q z).card = Q.card/2)
    (f : Trial T d) :
    (P.card:ℝ)^2 - 4*(2:ℝ)^d * peak (row (columnTable f) d) P I ≤
      2*P.card*((P \ Q).card:ℝ) + 1 + 4*|directError (lo Q z ×ˢ hi Q z) f| + 2*medianFee Q z f := by
  have t := peak_below a j m (columnTable f) (singletons d)
  rw [crossError,hitError,crossFee,singleton_table] at t
  exact t

theorem trial_peak (a : Q ⊆ P) (j : z ∈ I) (m : (lo Q z).card = Q.card/2)
    (v : Cover Q h K E) (f : Trial T d) :
    trialPeakError P I f ≤ coarseCost P Q h d + 4*(∑ i ∈ range K, |directError (E i) f|) +
      4*|directError (lo Q z ×ˢ hi Q z) f| + 2*medianFee Q z f := by
  have t : 0 ≤ ∑ i ∈ range K, |directError (E i) f| := sum_nonneg fun _ _ => abs_nonneg _
  have u : 0 ≤ medianFee Q z f := by unfold medianFee; positivity
  rw [trialPeakError,abs_le,coarseCost]
  constructor
  · linarith only [trial_lower a j m f,t,
      show 0 ≤ 4*(2:ℝ)^d*(P \ Q).card + 4*P.card*(h:ℝ) by positivity]
  · linarith only [v.upper a ⟨z,j⟩ f,u,abs_nonneg (directError (lo Q z ×ˢ hi Q z) f),
      show 0 ≤ 2*P.card*((P \ Q).card:ℝ) by positivity]

theorem cut_links (Q : Finset ℕ) (z : ℕ) : lo Q z ×ˢ hi Q z ⊆ links Q := by
  intro e i
  obtain ⟨l,r⟩ := mem_product.mp i
  exact mem_links.mpr ⟨(mem_filter.mp l).1,(mem_filter.mp r).1,
    fun a => disjoint_left.mp (cut_disjoint _ _) l (a.symm ▸ r)⟩

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {X d : ℕ} {T Q : Finset ℕ} {B W r : ℝ}

theorem PoolControl.direct_mean (v : PoolControl X T W B) (s : Pruned X T Q W B)
    (m : boundedRare X d W B) (u : (d:ℝ) ≤ 4*L X)
    {E : Edges} (a : E ⊆ links Q) (p : 0 < r) (t : r^4 ≤ W) :
    (∑ f : Trial T d, |directError E f|) ≤ trials T d * (20*(size X:ℝ)^2/r^2) := by
  have w := sum_mul_sq_le_sq_mul_sq (univ : Finset (Trial T d)) (fun _ => (1:ℝ))
    (fun f => |directError E f|)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs] at w
  have z := trials_nonneg T d
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (trials T d),mul_assoc]
  refine w.trans (mul_le_mul_of_nonneg_left ((v.variance m s a u).trans ?_) z)
  apply mul_le_mul_of_nonneg_left _ z
  calc
    _ ≤ 400 * (size X:ℝ)^4 / r^4 := by gcongr;norm_num
    _ = _ := by rw [div_pow,mul_pow,← pow_mul,← pow_mul];norm_num

theorem PoolControl.median_mean (v : PoolControl X T W B) (s : Pruned X T Q W B)
    (u : (d:ℝ) ≤ 4*L X) (z : ℕ) :
    (∑ f : Trial T d, medianFee Q z f) ≤ trials T d * (8*(size X:ℝ)^3/(2:ℝ)^d) := by
  have l : lo Q z ⊆ Q := filter_subset _ _
  have h : hi Q z ⊆ Q := filter_subset _ _
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),sum_mul]
  simp only [medianFee,mul_right_comm ((2:ℝ)^d) _ ((2:ℝ)^d),← sq ((2:ℝ)^d)]
  exact trial_extra v u s l h (cut_disjoint _ _)

theorem PoolControl.coarse (v : PoolControl X T W B) (s : Pruned X T Q W B)
    (m : boundedRare X d W B) (u : (d:ℝ) ≤ 4*L X)
    (p : 0 < r) (t : r^4 ≤ W) {h K : ℕ} (b : 0 < h) (y : Q.card < K*h) :
    (∑ f : Trial T d, trialPeakError (primes X) (cuts X) f) ≤
      trials T d * (coarseCost (primes X) Q h d + 4*(K+1:ℝ)*(20*(size X:ℝ)^2/r^2)
        + 2*(8*(size X:ℝ)^3/(2:ℝ)^d)) := by
  obtain ⟨z,j,o⟩ := at_rank s.1 (Nat.div_le_self Q.card 2)
  obtain ⟨E,g⟩ := cover_exists s.1 b y
  have c := sum_le_sum (s := univ) (fun (f : Trial T d) _ => trial_peak s.1 j o g f)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,
    show (Fintype.card (Trial T d):ℝ) = trials T d from rfl] at c
  rw [sum_comm (s := univ) (t := range K)] at c
  have w : (∑ i ∈ range K, ∑ f : Trial T d, |directError (E i) f|) ≤
      K * (trials T d * (20*(size X:ℝ)^2/r^2)) := by
    rw [← card_range K,← nsmul_eq_mul,← sum_const,card_range]
    exact sum_le_sum fun i h => v.direct_mean s m u (g.sub i h) p t
  linarith only [c,w,v.direct_mean s m u (cut_links Q z) p t,v.median_mean s u z]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {n r l W B N H J c : ℝ}

theorem direct_net (a : 1 ≤ r) (v : r ≤ n) :
    ∃ h K : ℕ, 0 < h ∧ n < (K:ℝ)*h ∧ (h:ℝ) ≤ 2*(n/r) ∧ (K:ℝ)+1 ≤ 3*r := by
  have p : 0 < r := zero_lt_one.trans_le a
  have t : 1 ≤ n/r := (one_le_div p).mpr v
  have w := Nat.le_ceil (n/r)
  have h := t.trans w
  refine ⟨⌈n/r⌉₊,⌊r⌋₊+1,by exact_mod_cast h,?_,?_,?_⟩
  · push_cast
    exact ((div_le_iff₀' p).mp w).trans_lt
      (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (zero_lt_one.trans_le h))
  · linarith only [t,Nat.ceil_lt_add_one (by linarith : 0 ≤ n/r)]
  · push_cast
    linarith only [Nat.floor_le p.le,a]

theorem net_fee (a : 1 ≤ r) (v : r ≤ n)
    (z : c ≤ n/r) (e : N*c ≤ n^2/r) (y : H ≤ 2*(n/r)) (j : J+1 ≤ 3*r) :
    4*N*c + 4*n*H + 2*n*c + 1 + 4*(J+1)*(20*n^2/r^2) ≤ 255*n^2/r := by
  have p : 0 < r := zero_lt_one.trans_le a
  have b : 0 < n := p.trans_le v
  have i : 1 ≤ n^2/r := (one_le_div p).mpr (by nlinarith)
  have g := mul_le_mul_of_nonneg_left z b.le
  have f := mul_le_mul_of_nonneg_left y b.le
  have t : 4*(J+1)*(20*n^2/r^2) ≤ 240*n^2/r := calc
    _ ≤ 4*(3*r)*(20*n^2/r^2) := by gcongr
    _ = _ := by field_simp; ring
  simp only [div_eq_mul_inv] at i e g f t ⊢
  linarith only [i,e,g,f,t]

theorem element_fee (a : 1 ≤ r) (t : r^4 ≤ W) (g : 1 ≤ l) (u : 0 ≤ B) (p : 0 < n)
    (z : B*l^2*W*exp (4*l/W) ≤ n) (q : N ≤ n*l^2) :
    B ≤ n/r ∧ B*(N*exp (4*l/W)) ≤ n^2/W ∧ N*B ≤ n^2/r := by
  have i := zero_lt_one.trans_le a
  have h := (le_self_pow₀ a (by decide : 4 ≠ 0)).trans t
  have w := i.trans_le h
  have l' := zero_lt_one.trans_le g
  have j : 1 ≤ exp (4*l/W) := Real.one_le_exp (by positivity)
  have m := (le_mul_of_one_le_right (by positivity : 0 ≤ B*l^2*W) j).trans z
  have e : B*l^2 ≤ n/r := (le_div_iff₀ i).mpr
    ((mul_le_mul_of_nonneg_left h (by positivity)).trans m)
  refine ⟨(le_mul_of_one_le_right u (one_le_pow₀ g)).trans e,?_,?_⟩
  · rw [le_div_iff₀ w]
    calc
      _ ≤ B*(n*l^2*exp (4*l/W))*W := by gcongr
      _ = n * (B*l^2*W*exp (4*l/W)) := by ring
      _ ≤ n^2 := by rw [sq n];exact mul_le_mul_of_nonneg_left z p.le
  · calc
      _ ≤ n*l^2*B := by gcongr
      _ = n*(B*l^2) := by ring
      _ ≤ n*(n/r) := mul_le_mul_of_nonneg_left e p.le
      _ = _ := by ring

theorem PoolControl.budget {X d : ℕ} {T : Finset ℕ}
    (v : PoolControl X T W B) (j : 1 ≤ r) (t : r^4 ≤ W) (i : r ≤ size X) (p : 0 ≤ B)
    (z : B*L X^2*W*exp (4*L X/W) ≤ size X)
    (u : (d:ℝ) ≤ 4*L X) (q : (2:ℝ)^d ≤ size X*L X^2) :
    (∑ f : Trial T d, trialPeakError (primes X) (cuts X) f) ≤
      trials T d * (255*(size X:ℝ)^2/r + 16*(size X:ℝ)^3/(2:ℝ)^d) := by
  obtain ⟨Q,s⟩ := v.prune
  obtain ⟨h,K,b,x,y,g⟩ := direct_net j i
  have c : Q.card < K*h := (card_le_card s.1).trans_lt (show size X < K*h by exact_mod_cast x)
  have n := (zero_lt_one.trans_le j).trans_le i
  obtain ⟨l,m,e⟩ := element_fee j t (by linarith [v.room.high]) p n z q
  apply (v.coarse s m u (zero_lt_one.trans_le j) t b c).trans
  apply mul_le_mul_of_nonneg_left _ (trials_nonneg _ _)
  have a := net_fee j i (s.2.1.trans l)
    ((mul_le_mul_of_nonneg_left s.2.1 (show (0:ℝ) ≤ 2^d by positivity)).trans e) y g
  unfold coarseCost
  unfold size at a ⊢
  simp only [div_eq_mul_inv] at a ⊢
  linarith only [a]

theorem absorbed {b : ℝ} (p : 0 < b) (t : b ≤ 1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^(1-b) * L X^2 * saving b X * exp (4*L X/saving b X) ≤ size X := by
  have s := F_small.eventually (gt_mem_nhds (show 0 < b/10 by positivity))
  filter_upwards [good_logs,eventually_size,s,F_top.eventually (eventually_ge_atTop (log 8)),
    (saving_large p).eventually (eventually_ge_atTop (8/b))] with X g v a i w
  have l := g.2.1
  have f := g.2.2
  have n : 0 < X := by linarith [g.1]
  have z : 0 < saving b X := exp_pos _
  have y : 4*L X / saving b X ≤ b*L X/2 := (div_le_iff₀ z).mpr (by
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp w) l.le])
  apply le_of_mul_le_mul_right _ (show 0 < 8*L X by positivity)
  refine le_trans (b := (X:ℝ)) ?_ (by unfold L;linarith only [v.2.2.1])
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) z.ne',log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity),log_pow,log_exp,log_mul (by norm_num) l.ne',
    show log X = L X from rfl,show log (L X) = F X from rfl,saving,log_exp]
  change 4 * L X / exp (b * F X) ≤ b * L X / 2 at y
  push_cast
  linarith only [y,i,(div_lt_iff₀ l).mp a,mul_le_mul_of_nonneg_right t f.le]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {T : Finset ℕ} {X d k : ℕ} {η : ℝ}

def resolution (η : ℝ) (X : ℕ) := saving (columnPower η / 4) X

def directRelative (X : ℕ) (f : Trial T d) (k : ℕ) :=
  |4*(2:ℝ)^k * peak (row (columnTable f) k) (primes X) (cuts X) / (size X:ℝ)^2 - 1|

theorem resolution_pow (η : ℝ) (X : ℕ) : resolution η X ^ 4 = saving (columnPower η) X := by
  rw [resolution,saving,saving,← exp_nat_mul]
  push_cast
  congr 1
  ring

theorem resolution_top (p : 0 < η) : Tendsto (resolution η) atTop atTop :=
  saving_large (by have := columnPower_pos p; positivity)

theorem resolution_range (p : 0 < η) (t : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ resolution η X ∧ resolution η X ≤ size X := by
  have b := columnPower_small p
  filter_upwards [eventually_size,(resolution_top p).eventually (eventually_ge_atTop 1)]
    with X v r
  have i : 1 ≤ L X := by unfold L; linarith [v.2.1]
  refine ⟨r,?_⟩
  rw [resolution,saving_log (zero_lt_one.trans_le i)]
  exact (Real.rpow_le_self_of_one_le i (by linarith : columnPower η/4 ≤ 1)).trans
    (by unfold L;linarith [v.2.2.2,v.2.1])

theorem direct_eq (p : 1 ≤ size X) (f : Trial T d) :
    directRelative X f d = trialPeakError (primes X) (cuts X) f / (size X:ℝ)^2 := by
  have u : 0 < size X := p
  rw [directRelative,div_sub_one (by positivity : (size X:ℝ)^2 ≠ 0),abs_div,
    abs_of_nonneg (sq_nonneg (size X:ℝ))]
  rfl

theorem direct_profile (a : 0 < η) (t : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ, FullPool η X T → ∀ d ≤ cols X 2,
      (∑ f : Trial T d, directRelative X f d) ≤
        trials T d * (255 / resolution η X + 16*size X/(2:ℝ)^d) := by
  have y : columnPower η ≤ 1 := by linarith [columnPower_small a]
  filter_upwards [n_scale,full_control a t,resolution_range a t,absorbed (columnPower_pos a) y,
    samples] with X q c i z g
  intro T h d u
  have b := (column_bounds q.1 q.2.2 (by norm_num : (0:ℝ) ≤ 2)).1
  rw [Real.rpow_two] at b
  have e := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) u).trans b
  have m := (Nat.cast_le (α := ℝ) |>.mpr u).trans (g 2 (by norm_num) le_rfl).right
  have p : 0 < size X := q.2.2
  have v := (c T h).budget i.1 (resolution_pow η X).le i.2 (by positivity) z m e
  simp_rw [direct_eq q.2.2]
  rw [← sum_div,div_le_iff₀ (by positivity)]
  exact v.trans_eq (by ring)

theorem initialTrial (f : Trial T k) (g : Trial T d) (X : ℕ) :
    directRelative X (Fin.append f g) k = directRelative X f k := by
  have h : row (columnTable (Fin.append f g)) k = row (columnTable f) k := by
    funext q j
    have c : j.val < k+d := j.isLt.trans_le (Nat.le_add_right _ _)
    simp only [row,columnTable,dite_eq_left c,dite_eq_left j.isLt]
    rw [show Fin.append f g ⟨j.val,c⟩ = f j from Fin.append_left _ _ j]
  rw [directRelative,directRelative,h]

theorem initial_mean (u : k ≤ d) {v : ℝ}
    (e : (∑ f : Trial T k, directRelative X f k) ≤ trials T k * v) :
    (∑ f : Trial T d, directRelative X f k) ≤ trials T d * v := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
  let i : (Trial T k × Trial T j) ≃ Trial T (k+j) := Fin.appendEquiv k j
  rw [← i.sum_comp (fun f => directRelative X f k),Fintype.sum_prod_type_right]
  calc
    _ = ∑ _ : Trial T j, ∑ f : Trial T k, directRelative X f k :=
      sum_congr rfl fun g _ => sum_congr rfl fun f _ => initialTrial f g X
    _ ≤ ∑ _ : Trial T j, trials T k * v := sum_le_sum fun _ _ => e
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,show (Fintype.card (Trial T j):ℝ) = trials T j from rfl,
        trials_eq,trials_eq,trials_eq,pow_add]
      ring

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {T : Finset ℕ} {X k d : ℕ} {η : ℝ}

def ranks (X : ℕ) := Icc (startRank X) (cols X 2)

theorem ranks_card : ∀ᶠ X : ℕ in atTop, ((ranks X).card:ℝ) ≤ 8*F X := by
  filter_upwards [start_bounds,critical_size,F_top.eventually (eventually_ge_atTop 1),
    L_top.eventually (eventually_ge_atTop 3),n_scale] with X g i u a b
  have p : 0 < log 2 := by linarith [log_two_gt_d9]
  have v : 0 ≤ log (size X) := log_nonneg (by exact_mod_cast b.2.2)
  have s : ((cols X 2:ℝ)) ≤ (log (size X)+2*F X)/log 2 :=
    Nat.floor_le (a := (log (size X)+2*F X)/log 2) (div_nonneg (by linarith) p.le)
  have t : (log (size X)+1*F X)/log 2 < (cols X 1:ℝ)+1 := Nat.lt_floor_add_one _
  have y : 3 ≤ cols X 1 := by
    exact_mod_cast (show (3:ℝ) ≤ cols X 1 from a.trans (i 1 zero_le_one))
  have h : (startRank X:ℝ) = (cols X 1:ℝ)-3 := by
    rw [startRank,Nat.cast_sub y];norm_num
  rw [ranks,Nat.card_Icc,Nat.cast_sub (g.1.trans (Nat.le_succ _)),Nat.cast_succ,h]
  apply le_of_mul_le_mul_right _ p
  linarith only [(le_div_iff₀ p).mp s,(div_lt_iff₀ p).mp t,
    mul_le_mul_of_nonneg_right log_two_gt_d9.le (by linarith : 0 ≤ F X),log_two_lt_d9,u]

def trialCost (η : ℝ) (X : ℕ) := 2040*F X/resolution η X + 512/L X

def trialSum (X : ℕ) (f : Trial T d) := ∑ i ∈ ranks X, directRelative X f i

theorem trial_total (p : 0 < η) (a : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ, FullPool η X T →
      (∑ f : Trial T (cols X 2), trialSum X f) ≤ trials T (cols X 2) * trialCost η X := by
  filter_upwards [direct_profile p a,ranks_card,start_bounds,good_logs]
    with X v t u g
  intro T o
  unfold trialSum
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ ranks X, trials T (cols X 2) * (255/resolution η X + 16*size X/(2:ℝ)^i) :=
      sum_le_sum fun _ j => initial_mean (mem_Icc.mp j).2 (v T o _ (mem_Icc.mp j).2)
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ (trials_nonneg _ _)
      apply add_le_add
      · have y : 0 < resolution η X := exp_pos _
        exact (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ 255/resolution η X)).trans_eq
          (by ring)
      · have h := mul_le_mul_of_nonneg_left (reciprocal_powers (startRank X) (cols X 2))
          (show 0 ≤ 16*(size X:ℝ) by positivity)
        rw [mul_sum] at h
        simp only [← mul_div_assoc,mul_one] at h
        apply h.trans
        rw [div_le_div_iff₀ (by positivity) g.2.1]
        linarith only [u.2.2]

theorem trialCost_top (p : 0 < η) : Tendsto (trialCost η) atTop (𝓝 0) := by
  have t := isLittleO_log_rpow_rpow_atTop (1:ℕ) (half_pos (half_pos (columnPower_pos p)))
  have a : Tendsto (fun X => F X / resolution η X) atTop (𝓝 0) := by
    have g := t.tendsto_div_nhds_zero.comp L_top
    refine g.congr' ?_
    filter_upwards [good_logs] with X i
    simp only [Function.comp_apply,Real.rpow_natCast,pow_one,resolution,saving_log i.2.1,F]
    rw [show columnPower η/2/2 = columnPower η/4 by ring]
  unfold trialCost
  simpa only [mul_zero,add_zero,← mul_div_assoc] using
    (a.const_mul 2040).add (L_top.const_div_atTop 512)

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {T : Finset ℕ} {X k d : ℕ} {η : ℝ}

theorem singleton_draw (h : T ⊆ testPrimes k 8) (f : Trial T d) :
    ∃ g : Draw k d, tested primeTable g = columnTable f := by
  have y (i : Fin d) : ∃ j ∈ range k, primeCol j = (f i).val :=
    mem_image.mp (mem_filter.mp (h (f i).property)).1
  choose j v a using y
  let g : Draw k d := fun i => ⟨{j i},mem_powerset.mpr (singleton_subset_iff.mpr (v i))⟩
  refine ⟨g,?_⟩
  funext q i
  by_cases b : i < d
  · simp only [tested,columnTable,dite_eq_left b,g,response,walsh,prod_singleton,sgn,
      primeTable,a]
    split <;> simp_all
  · simp [tested,columnTable,b]

theorem trial_band : ∀ᶠ X : ℕ in atTop, ∀ {T : Finset ℕ} {k : ℕ}, T ⊆ testPrimes k 8 →
    ∀ f : Trial T (cols X 2), trialSum X f < 1/2 → ExactBand X (columnTable f) := by
  filter_upwards [quota_factor,good_logs,n_scale,eventually_quota,start_bounds] with X q g v a s
  intro T k h f b
  obtain ⟨u,i⟩ := singleton_draw h f
  rw [← i]
  have m : u ∉ badPrefix X k (cols X 2) (startRank X) (1/2) := by
    intro y
    apply (mem_filter.mp y).2
    intro j t
    rw [initialError,i]
    exact lt_of_le_of_lt
      (single_le_sum (f := directRelative X f) (fun _ _ => abs_nonneg _) (show j ∈ ranks X from t)) b
  exact (transition_of_errors u v.2.2 a.2 g.2.1 s.1 s.2.1 m).band v.1 g.2.2 v.2.2 (by omega) q

def badTrials (X : ℕ) (T : Finset ℕ) :=
  (univ : Finset (Trial T (cols X 2))).filter fun f => ¬ExactBand X (columnTable f)

theorem most_trials (p : 0 < η) (a : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ T : Finset ℕ, FullPool η X T →
      ((badTrials X T).card:ℝ) ≤ trials T (cols X 2) * (2*trialCost η X) := by
  filter_upwards [trial_total p a,trial_band] with X t v
  intro T g
  have y := t T g
  obtain ⟨_,k,_,_,h,_⟩ := g
  have m (f : Trial T (cols X 2)) (i : f ∈ badTrials X T) : 1/2 ≤ trialSum X f :=
    le_of_not_gt fun s => (mem_filter.mp i).2 (v h f s)
  have r : ((badTrials X T).card:ℝ)*(1/2) ≤ trials T (cols X 2) * trialCost η X := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum m).trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sum_nonneg fun _ _ => abs_nonneg _)).trans y)
  linarith only [r]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {T : Finset ℕ} {d : ℕ}

def freshTrials (T : Finset ℕ) (d : ℕ) :=
  (univ : Finset (Trial T d)).filter Function.Injective

def repeats (T : Finset ℕ) (p : Fin d × Fin d) :=
  (univ : Finset (Trial T d)).filter fun f => f p.1 = f p.2

theorem repeats_le (T : Finset ℕ) (p : Fin d × Fin d) (h : p.1 ≠ p.2) :
    (repeats T p).card * T.card ≤ Fintype.card (Trial T d) := by
  rw [← Fintype.card_coe T,← card_univ,← card_product,← card_univ]
  apply card_le_card_of_injOn (fun a : Trial T d × T => Function.update a.1 p.1 a.2)
    (fun _ _ => mem_univ _)
  rintro ⟨f,x⟩ v ⟨g,y⟩ w e
  have a : f p.1 = f p.2 := (mem_filter.mp (mem_product.mp v).1).2
  have b : g p.1 = g p.2 := (mem_filter.mp (mem_product.mp w).1).2
  change Function.update f p.1 x = Function.update g p.1 y at e
  have u (i : Fin d) (j : i ≠ p.1) : f i = g i := by
    simpa only [Function.update_of_ne j] using congrFun e i
  apply Prod.ext
  · change f = g
    funext i
    by_cases j : i = p.1
    · rw [j,a,b,u _ h.symm]
    exact u i j
  · simpa using congrFun e p.1

theorem duplicate_bound (T : Finset ℕ) (d : ℕ) :
    ((univ : Finset (Trial T d)).filter fun f => ¬ Function.Injective f).card * T.card ≤
      d^2 * Fintype.card (Trial T d) := by
  let D := (univ : Finset (Fin d × Fin d)).filter fun p => p.1 ≠ p.2
  have v : D.card ≤ d^2 := by
    simpa [sq] using (card_le_univ D)
  have i : (univ.filter fun f : Trial T d => ¬ Function.Injective f) ⊆
      D.biUnion (repeats T) := by
    intro f g
    have h := (mem_filter.mp g).2
    unfold Function.Injective at h
    push Not at h
    obtain ⟨j,k,t,q⟩ := h
    exact mem_biUnion.mpr ⟨(j,k),mem_filter.mpr ⟨mem_univ _,q⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩
  calc
    _ ≤ (∑ p ∈ D, (repeats T p).card) * T.card :=
      Nat.mul_le_mul_right _ ((card_le_card i).trans card_biUnion_le)
    _ ≤ ∑ _ ∈ D, Fintype.card (Trial T d) := by
      rw [sum_mul]
      exact sum_le_sum fun p u => repeats_le T p (mem_filter.mp u).2
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ v

theorem fresh_half (v : 0 < T.card) (h : 2*d^2 ≤ T.card) :
    trials T d ≤ 2*((freshTrials T d).card:ℝ) := by
  have m := duplicate_bound T d
  have q := Nat.mul_le_mul_right (Fintype.card (Trial T d)) h
  have t := (card_filter_add_card_filter_not (s := univ) (@Function.Injective (Fin d) T)).trans
    card_univ
  unfold trials freshTrials
  norm_cast
  apply le_of_mul_le_mul_right _ v
  linarith only [m,q,congrArg (· * T.card) t]

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

variable {η W : ℝ} {X d : ℕ} {T : Finset ℕ}

def freshFailures (X : ℕ) (T : Finset ℕ) :=
  (freshTrials T (cols X 2)).filter fun f => ¬ExactBand X (columnTable f)

theorem BiasRoom.fresh (r : BiasRoom (L X) W T.card) (h : (d:ℝ) ≤ 4*L X) :
    0 < trials T d ∧ trials T d ≤ 2*((freshTrials T d).card:ℝ) := by
  have a := r.lp
  have v : 32 ≤ W^6 := by
    have t := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) r.wide 6
    linarith
  have u := mul_le_mul_of_nonneg_left v (sq_nonneg (L X))
  have q : 0 < (T.card:ℝ) := lt_of_lt_of_le (by positivity : 0 < L X^2*32) (u.trans r.many)
  have m := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  have y : 2*(d:ℝ)^2 ≤ T.card := by linarith only [m,u,r.many]
  refine ⟨?_,fresh_half (by exact_mod_cast q) (by exact_mod_cast y)⟩
  rw [trials_eq]
  positivity

theorem most_fresh (p : 0 < η) (a : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧ ∀ T : Finset ℕ, FullPool η X T →
      0 < (freshTrials T (cols X 2)).card ∧
      ((freshFailures X T).card:ℝ) ≤ (freshTrials T (cols X 2)).card * (4*trialCost η X) := by
  filter_upwards [full_control p a,most_trials p a,samples,good_logs,eventually_quota]
    with X c y s g q
  refine ⟨q.1,?_⟩
  intro T t
  obtain ⟨z,u⟩ := (c T t).room.fresh (s 2 (by norm_num) le_rfl).right
  have b : freshFailures X T ⊆ badTrials X T := fun _ h =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have v : 0 ≤ trialCost η X := by
    have := g.2.1
    have := g.2.2
    have : 0 < resolution η X := exp_pos _
    unfold trialCost
    positivity
  refine ⟨?_,(Nat.cast_le.mpr (card_le_card b)).trans ((y T t).trans ?_)⟩
  · exact_mod_cast (show (0:ℝ) < (freshTrials T (cols X 2)).card by linarith only [z,u])
  · exact (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ 2*trialCost η X)).trans_eq (by ring)

theorem prime_band (p : 0 < η) (a : η ≤ 1) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧
      let T := pool (longPrefix η X)
      ((freshFailures X T).card:ℝ) < (freshTrials T (cols X 2)).card * ε := by
  filter_upwards [most_fresh p a,standard_pool p a,(trialCost_top p).eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity))] with X g t h
  obtain ⟨z,u⟩ := g.2 _ t
  refine ⟨g.1, u.trans_lt (mul_lt_mul_of_pos_left ?_ (by exact_mod_cast z))⟩
  linarith

theorem exists_fresh (p : 0 < η) (a : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ quota X ∧
      ∃ f : Trial (pool (longPrefix η X)) (cols X 2),
        Function.Injective f ∧ ExactBand X (columnTable f) := by
  filter_upwards [prime_band p a zero_lt_one] with X g
  refine ⟨g.1,?_⟩
  by_contra! h
  let T := pool (longPrefix η X)
  have u : freshTrials T (cols X 2) ⊆ freshFailures X T := fun f t =>
    mem_filter.mpr ⟨t,h f (mem_filter.mp t).2⟩
  have m := g.2
  dsimp only at m
  rw [mul_one] at m
  exact (not_lt_of_ge (Nat.cast_le.mpr (card_le_card u))) m

end
end GoldbachResearchTail.PF06.Balance
