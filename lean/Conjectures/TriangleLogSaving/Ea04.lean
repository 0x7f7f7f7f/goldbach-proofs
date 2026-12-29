import Conjectures.TriangleLogSaving.Fb13

noncomputable section
namespace EAWindow
open scoped Classical Topology
open FB Finset Filter
open Real (log exp tendsto_log_atTop log_pow log_le_log log_natCast_nonneg)

-- The two applications of the bucket estimate separate the moving interval
-- from the unordered factor threshold. Adapted from zhilizeng6648's FB13
-- Adaptive, Ratio, Harmonic, Weight and Quantile arguments.

private theorem same_bin {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 < w) (he : ⌊a / w⌋₊ = ⌊b / w⌋₊) : |a-b| ≤ w := by
  have ha₁ := Nat.floor_le (div_nonneg ha hw.le)
  have ha₂ := Nat.lt_floor_add_one (a/w)
  have hb₁ := Nat.floor_le (div_nonneg hb hw.le)
  have hb₂ := Nat.lt_floor_add_one (b/w)
  rw [he] at ha₁ ha₂
  have h₁ : a / w - b / w ≤ 1 := by linarith
  have h₂ : b / w - a / w ≤ 1 := by linarith
  rw [← sub_div, div_le_iff₀ hw, one_mul] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨h₁, h₂⟩

-- Select one fixed window per occupied interval of mass width w.
private theorem bucket_bound {s : Finset ℕ} (M : ℕ → ℝ) (A : ℕ → ℕ → ℝ)
    {B w R : ℝ} (hB : 0 ≤ B) (hw : 0 < w) (hR : 0 ≤ R)
    (hm : ∀ n ∈ s, 0 ≤ M n ∧ M n ≤ B*w)
    (hv : ∀ n ∈ s, ∀ m ∈ s, |A n n - A n m| ≤ |M n - M m|)
    (hh : ∀ m ∈ s, (∑ n ∈ s, |A n m|) ≤ R) :
    (∑ n ∈ s, |A n n|) ≤ (B+1)*R + s.card*w := by
  let f : ℕ → ℕ := fun n => ⌊M n / w⌋₊
  let S := s.image f
  have hS : S ⊆ range (⌊B⌋₊+1) := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor ((div_le_iff₀ hw).mpr (hm n hn).2)))
  have hcard : (S.card:ℝ) ≤ B+1 := by
    have hc := card_le_card hS
    rw [card_range] at hc
    exact (Nat.cast_le.mpr hc).trans (by rw [Nat.cast_add, Nat.cast_one]; gcongr; exact Nat.floor_le hB)
  have hrep : ∀ j, ∃ m, j ∈ S → m ∈ s ∧ f m = j := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨m, hm', he⟩ := mem_image.mp hj
      exact ⟨m, fun _ => ⟨hm', he⟩⟩
    exact ⟨0, fun he => (hj he).elim⟩
  choose r hr using hrep
  calc
    _ ≤ ∑ n ∈ s, ((∑ j ∈ S, |A n (r j)|) + w) := by
      refine sum_le_sum fun n hn => ?_
      have hj : f n ∈ S := mem_image_of_mem _ hn
      obtain ⟨hm', he⟩ := hr (f n) hj
      have he' := (hv n hn _ hm').trans (same_bin (hm n hn).1 (hm _ hm').1 hw he.symm)
      have hd : |A n (r (f n))| ≤ ∑ j ∈ S, |A n (r j)| :=
        single_le_sum (f := fun j => |A n (r j)|) (fun _ _ => abs_nonneg _) hj
      linarith only [hd, he', abs_sub_abs_le_abs_sub (A n n) (A n (r (f n)))]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_comm, sum_const, nsmul_eq_mul]
      refine add_le_add_left ?_ _
      have ht := sum_le_card_nsmul S (fun j => ∑ n ∈ s, |A n (r j)|) R
        (fun j hj => hh _ (hr j hj).1)
      rw [nsmul_eq_mul] at ht
      exact ht.trans (mul_le_mul_of_nonneg_right hcard hR)

-- Both nonnegative weights start at L, take their own values in the window,
-- then vanish. Their difference vanishes outside, and each decreases with n.
private def plateau (n x : ℕ) (L a : ℝ) : ℝ :=
  if lo n < x then if x ≤ hi n then a else L else 0

private theorem plateau_bounds {n x : ℕ} {L a : ℝ} (ha : 0 ≤ a) (hL : a ≤ L) :
    0 ≤ plateau n x L a ∧ plateau n x L a ≤ L := by
  unfold plateau
  split
  · split
    · exact ⟨ha,hL⟩
    exact ⟨ha.trans hL,le_rfl⟩
  exact ⟨le_rfl,ha.trans hL⟩

private theorem plateau_anti {n m x : ℕ} {L a b : ℝ} (hnm : n ≤ m)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ L) :
    plateau m x L b ≤ plateau n x L a := by
  have hl : lo n ≤ lo m := by unfold lo; omega
  have hu : hi n ≤ hi m := by unfold hi; omega
  unfold plateau
  split_ifs <;> first | omega | linarith

private theorem plateau_diff (n x : ℕ) (L a b : ℝ) :
    plateau n x L a - plateau n x L b = if x ∈ window n then a-b else 0 := by
  simp only [plateau, window, mem_Ioc]
  split_ifs <;> first | omega | simp

private def price (C x : ℕ) : ℝ := (1 + coeff C x) * primeInd x

private theorem price_nonneg (C x : ℕ) : 0 ≤ price C x := by
  have h : 0 ≤ coeff C x := sum_nonneg fun _ _ => by positivity
  unfold price primeInd
  split <;> positivity

-- The harmonic comparison follows PF.coeff_bound from our PF17 work.
private theorem price_le {X x : ℕ} (hx : x ≤ X) (hX : 2 ≤ log X) (C : ℕ) :
    price C x ≤ 2 * log X := by
  have hs : ((Icc C (x/C)).filter Nat.Prime) ⊆ Icc 1 X := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hp'.pos, (mem_Icc.mp h).2.trans ((Nat.div_le_self _ _).trans hx)⟩
  have hc : coeff C x ≤ 1 + log X := by
    unfold coeff
    simp only [one_div]
    calc
      _ ≤ ∑ p ∈ Icc 1 X, (p:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hs fun p _ _ => by positivity
      _ = (harmonic X : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      _ ≤ _ := harmonic_le_one_add_log X
  unfold price primeInd
  split <;> linarith

private theorem price_anti {C D : ℕ} (hC : 0 < C) (hCD : C ≤ D) (x : ℕ) :
    price D x ≤ price C x := by
  have hs : ((Icc D (x/D)).filter Nat.Prime) ⊆ ((Icc C (x/C)).filter Nat.Prime) := by
    intro p hp
    obtain ⟨h,hp'⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hCD.trans h₁,h₂.trans (Nat.div_le_div_left hCD hC)⟩,hp'⟩
  have hc : coeff D x ≤ coeff C x := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
  unfold price primeInd
  split <;> linarith

private theorem coarse_bounds {X : ℕ} (hX : 2 ≤ log X) (C x : ℕ) :
    0 ≤ roughInd C x ∧ roughInd C x ≤ 2 * log X := by
  unfold roughInd
  split <;> constructor <;> linarith

private theorem coarse_anti {C D : ℕ} (h : C ≤ D) (x : ℕ) : roughInd D x ≤ roughInd C x := by
  unfold roughInd
  split_ifs <;> first | omega | norm_num

private def full (X : ℕ) (c : ℕ → ℕ) (n x : ℕ) :=
  plateau n x (2 * log X) (roughInd (c n) x)

private def approx (X : ℕ) (c : ℕ → ℕ) (n x : ℕ) :=
  plateau n x (2 * log X) (price (c n) x)

private def mass (X : ℕ) (c : ℕ → ℕ) (n : ℕ) :=
  ∑ x ∈ Ioc 0 X, (full X c n x + approx X c n x)

private def frozen (c : ℕ → ℕ) (k n : ℕ) :=
  FB.residual k (c n) (lo n) (hi n)

private theorem frozen_diag (c : ℕ → ℕ) (n : ℕ) :
    count n (c n) - model n (c n) = frozen c n n := by
  unfold count model pairs frozen FB.residual
  rw [← sum_boole, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hp : x.Prime <;> by_cases hq : (n-x).Prime <;> by_cases h : c n ≤ x.minFac <;>
    simp [FB.rem, roughInd, primeInd, hp, hq, h]

private theorem frozen_sum {X n : ℕ} (hn : n ∈ ev X) (c : ℕ → ℕ) (k : ℕ) :
    frozen c k n = ∑ x ∈ Ioc 0 X, (full X c n x - approx X c n x) * primeInd (k-x) := by
  have hn' := (mem_Ico.mp (mem_filter.mp hn).1).2
  have hs : window n ⊆ Ioc 0 X := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    unfold hi at hu
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  simp only [full, approx, plateau_diff, ite_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr hs]
  rfl

private theorem mass_bounds {X : ℕ} (hX : 2 ≤ log X) (c : ℕ → ℕ) (n : ℕ) :
    0 ≤ mass X c n ∧ mass X c n ≤ (X:ℝ) * (4 * log X) := by
  have he : ∀ x ∈ Ioc 0 X, 0 ≤ full X c n x + approx X c n x ∧
      full X c n x + approx X c n x ≤ 4 * log X := by
    intro x hx
    have h₁ : 0 ≤ full X c n x ∧ full X c n x ≤ 2 * log X :=
      plateau_bounds (coarse_bounds hX _ _).1 (coarse_bounds hX _ _).2
    have h₂ : 0 ≤ approx X c n x ∧ approx X c n x ≤ 2 * log X :=
      plateau_bounds (price_nonneg _ _) (price_le (mem_Ioc.mp hx).2 hX _)
    exact ⟨add_nonneg h₁.1 h₂.1, by linarith only [h₁.2, h₂.2]⟩
  refine ⟨sum_nonneg fun x hx => (he x hx).1, ?_⟩
  have hu := sum_le_card_nsmul (Ioc 0 X) _ _ fun x hx => (he x hx).2
  rw [nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at hu
  exact hu

private theorem term_diff {u v a b : ℝ} (ha : a ≤ u) (hb : b ≤ v) (k : ℕ) :
    |(u-v) * primeInd k - (a-b) * primeInd k| ≤ (u+v) - (a+b) := by
  unfold primeInd
  split <;> rw [abs_sub_le_iff] <;> constructor <;> linarith

private theorem frozen_diff {X n m : ℕ} {c : ℕ → ℕ} (hX : 2 ≤ log X)
    (hn : n ∈ ev X) (hm : m ∈ ev X) (hnm : n ≤ m)
    (hp : 0 < c n) (hc : c n ≤ c m) (k : ℕ) :
    |frozen c k n - frozen c k m| ≤ |mass X c n - mass X c m| := by
  rw [frozen_sum hn, frozen_sum hm, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_abs_self _))
  unfold mass
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x hx => term_diff ?_ ?_ _
  · exact plateau_anti hnm (coarse_bounds hX _ _).1 (coarse_anti hc x) (coarse_bounds hX _ _).2
  exact plateau_anti hnm (price_nonneg _ _) (price_anti hp hc x) (price_le (mem_Ioc.mp hx).2 hX _)

private theorem inner_estimate {X L N : ℝ} (hx : 0 < X) (hl : 6 ≤ L) (hn : N ≤ X) :
    (4*L^15 + 1)*(X^2/L^29) + N*(X/L^14) ≤ X^2/L^13 := by
  have hL : 0 < L := by linarith
  calc
    _ ≤ (5*L^15)*(X^2/L^29) + X*(X/L^14) := by
      have hp : 1 ≤ L^15 := one_le_pow₀ (by linarith)
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity))
        (mul_le_mul_of_nonneg_right hn (by positivity))
    _ = 6 * X^2 / L^14 := by field_simp; ring
    _ ≤ L * X^2 / L^14 := by gcongr
    _ = X^2 / L^13 := by field_simp

private theorem adapt_estimate {X L N : ℝ} (hx : 0 < X) (hl : 6 ≤ L) (hn : N ≤ X) :
    (4*L^7 + 1)*(X^2/L^13) + N*(X/L^6) ≤ X^2/L^5 := by
  have hL : 0 < L := by linarith
  calc
    _ ≤ (5*L^7)*(X^2/L^13) + X*(X/L^6) := by
      have hp : 1 ≤ L^7 := one_le_pow₀ (by linarith)
      exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity))
        (mul_le_mul_of_nonneg_right hn (by positivity))
    _ = 6 * X^2 / L^6 := by field_simp; ring
    _ ≤ L * X^2 / L^6 := by gcongr
    _ = X^2 / L^5 := by field_simp

private theorem adapt_usable {X n C : ℕ} (hn : n ∈ ev X)
    (hc : small n ≤ C ∧ 4*C^2 ≤ n) : usable X C ∧ PF.span X (lo n) (hi n) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hs : Nat.nthRoot 3 X ≤ Nat.nthRoot 3 n := by
    apply (Nat.le_nthRoot_iff (by decide)).mpr
    exact le_trans (Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))) hl
  unfold usable PF.span PF.cut lo hi
  unfold small at hc
  omega

private def total (X C : ℕ) :=
  ∑ x ∈ Ioc 0 X, (roughInd C x + price C x)

private theorem total_bounds {X : ℕ} (hX : 2 ≤ log X) (C : ℕ) :
    0 ≤ total X C ∧ total X C ≤ (X:ℝ) * (4 * log X) := by
  have he : ∀ x ∈ Ioc 0 X, 0 ≤ roughInd C x + price C x ∧
      roughInd C x + price C x ≤ 4 * log X := by
    intro x hx
    exact ⟨add_nonneg (coarse_bounds hX C x).1 (price_nonneg _ _),
      by linarith only [(coarse_bounds hX C x).2, price_le (mem_Ioc.mp hx).2 hX C]⟩
  refine ⟨sum_nonneg fun x hx => (he x hx).1, ?_⟩
  have hu := sum_le_card_nsmul (Ioc 0 X) _ _ fun x hx => (he x hx).2
  rw [nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero] at hu
  exact hu

private theorem total_diff {X n C D : ℕ} (hn : n ∈ ev X)
    (hp : 0 < C) (hc : C ≤ D) :
    |FB.residual n C (lo n) (hi n) - FB.residual n D (lo n) (hi n)| ≤
      |total X C - total X D| := by
  have hu := (mem_Ico.mp (mem_filter.mp hn).1).2
  have sub : Ioc (lo n) (hi n) ⊆ Ioc 0 X := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_Ioc.mp hx
    unfold hi at hy
    exact mem_Ioc.mpr (by omega)
  unfold FB.residual total
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (le_abs_self _))
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)) ?_
  exact sum_le_sum fun x _ => term_diff (coarse_anti hc x) (price_anti hp hc x) (n-x)

private theorem varying (h : FixedResidue) {c : ℕ → ℕ}
    (hc : ∀ᶠ n : ℕ in atTop, small n ≤ c n ∧ 4*(c n)^2 ≤ n) :
    InMean (fun n => count n (c n) - model n (c n)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h 29, eventually_ge_atTop N, eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop 6)] with X hfix hx hx' hL
  have hx₀ : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hl : 2 ≤ log X := by linarith
  have hl₀ : 0 < log X := by linarith
  have hcard : ((ev X).card:ℝ) ≤ X := by
    have he := card_filter_le (Ico X (2*X)) Even
    rw [Nat.card_Ico] at he
    exact Nat.cast_le.mpr (he.trans (by omega))
  have hmin : ∀ n ∈ ev X, X ≤ n := fun _ hn => (mem_Ico.mp (mem_filter.mp hn).1).1
  have hgood : ∀ n ∈ ev X, usable X (c n) ∧ PF.span X (lo n) (hi n) :=
    fun n hn => adapt_usable hn (hN n (hx.trans (hmin n hn)))
  have hpos : ∀ n ∈ ev X, 0 < c n :=
    fun n hn => (PF.cut_pos X).trans_le (hgood n hn).1.1
  have inner : ∀ m ∈ ev X, (∑ n ∈ ev X, |FB.residual n (c m) (lo n) (hi n)|) ≤
      (X:ℝ)^2 / (log X)^13 := by
    intro m hm
    let f := fun _ : ℕ => c m
    refine le_trans (bucket_bound (mass X f) (frozen f) ?_ ?_ ?_ ?_ ?_ ?_)
      (inner_estimate hx₀ hL hcard)
    · positivity
    · positivity
    · positivity
    · intro n _
      refine ⟨(mass_bounds hl f n).1, (mass_bounds hl f n).2.trans ?_⟩
      exact le_of_eq (by field_simp)
    · intro a ha b hb
      rcases le_total a b with hab | hba
      · exact frozen_diff hl ha hb hab (hpos m hm) le_rfl a
      rw [abs_sub_comm, abs_sub_comm (mass X f a)]
      exact frozen_diff hl hb ha hba (hpos m hm) le_rfl a
    · intro a ha
      exact hfix _ _ _ (hgood m hm).1 (hgood a ha).2
  simp only [frozen_diag]
  refine le_trans (bucket_bound (fun n => total X (c n))
    (fun n m => FB.residual n (c m) (lo n) (hi n)) ?_ ?_ ?_ ?_ ?_ inner)
    (adapt_estimate hx₀ hL hcard)
  · positivity
  · positivity
  · positivity
  · intro n _
    refine ⟨(total_bounds hl (c n)).1, (total_bounds hl (c n)).2.trans ?_⟩
    exact le_of_eq (by field_simp)
  · intro n hn m hm
    rcases le_total (c n) (c m) with hnm | hmn
    · exact total_diff hn (hpos n hn) hnm
    rw [abs_sub_comm, abs_sub_comm (total X (c n))]
    exact total_diff hn (hpos m hm) hmn

private theorem inmean_bound (u : ℕ → ℝ) (h : InMean u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in typical, |u n| * (log n)^4 ≤ ε*n := by
  apply (typical_iff _).mpr
  intro η hη
  have hl := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, eventually_ge_atTop 2, hl.eventually (eventually_gt_atTop (16/(ε*η))),
    hl.eventually (eventually_ge_atTop 1)] with X hX h2 hL h1
  change 16/(ε*η) < log X at hL
  change 1 ≤ log X at h1
  have hx : 0 < (X:ℝ) := by positivity
  have hxl : 0 < log X := zero_lt_one.trans_le h1
  have hx1 : 2 ≤ (X:ℝ) := by exact_mod_cast h2
  let P := fun n : ℕ => |u n| * (log n)^4 ≤ ε*n
  let di : DecidablePred (fun n => ¬ P n) := fun n => @instDecidableNot (P n) (Classical.propDecidable _)
  let A := @Finset.filter ℕ (fun n => ¬ P n) di (ev X)
  change (A.card:ℝ) < η*X
  have sub : A ⊆ ev X := filter_subset _ _
  have hcard : A.card * (ε*X) ≤ (X:ℝ)^2/(log X)^5 * (2*log X)^4 := by
    calc
      _ = ∑ _n ∈ A, ε*X := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ A, |u n| * (2*log X)^4 := by
        refine sum_le_sum fun n hn => ?_
        have hbad := (@Finset.mem_filter _ (fun n => ¬ P n) di (ev X) n).mp hn
        obtain ⟨hnx,hxn⟩ := mem_Ico.mp (mem_filter.mp hbad.1).1
        have hnn : 0 < (n:ℝ) := hx.trans_le (Nat.cast_le.mpr hnx)
        have hlog : log n ≤ 2 * log X := by
          rw [show 2 * log X = log ((X:ℝ)^2) by rw [log_pow]; norm_num]
          refine log_le_log hnn ?_
          exact_mod_cast (show n ≤ X^2 by nlinarith)
        exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnx) hε.le).trans
          ((le_of_not_ge hbad.2).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (log_natCast_nonneg n) hlog _) (abs_nonneg _)))
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg sub
          (fun n _ _ => abs_nonneg (u n))).trans hX) (by positivity)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ ε*X by positivity)
  refine lt_of_le_of_lt hcard ?_
  have ht := (div_lt_iff₀ (show 0 < ε*η by positivity)).mp hL
  have ha : 16 < log X * (ε*η) := ht
  field_simp
  nlinarith only [ha]

private theorem scaled (hp : Many) (c : ℕ → ℕ)
    (hm : InMean (fun n => count n (c n) - model n (c n))) : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in typical, |(log n)^2 * (count n (c n) - model n (c n))| ≤ ε * pc n := by
  intro ε hε
  filter_upwards [hp, inmean_bound _ hm (by positivity : 0 < ε / 20),
     (eventually_ge_atTop (2:ℕ)).filter_mono typical_le] with n hn hu h2
  have hlog := Real.log_pos (show 1 < (n:ℝ) by exact_mod_cast h2)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply le_of_mul_le_mul_right _ (show 0 < (log n)^2 by positivity)
  calc
    _ = |count n (c n) - model n (c n)| * (log n)^4 := by ring
    _ ≤ ε/20 * n := hu
    _ ≤ ε/20 * (20 * pc n * (log n)^2) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

private def discrepancy (t : ℕ) : ℝ := (∑ i ∈ Ioc 0 t, theta i) - (t : ℝ)

private lemma discrepancy_next (t : ℕ) :
    discrepancy (t+1) = discrepancy t + theta (t+1) - 1 := by
  unfold discrepancy
  rw [sum_Ioc_succ_top (Nat.zero_le t), Nat.cast_add_one]
  ring

-- The q = 1 case of the estimate from PF17.
private lemma discrepancy_bound :
    ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, N ≤ t →
      |discrepancy t| ≤ (1 / (log N)^4) * t := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (PF.arc_sw 0 4)
  filter_upwards [eventually_ge_atTop n, eventually_gt_atTop 1] with N hN h1
  intro t ht
  have hcut : PF.cut t - 1 ≤ t := by
    rw [PF.cut, Nat.add_sub_cancel]
    exact (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (Nat.pow_nthRoot_le (.inl (by decide)))
  have hs := hn t (hN.trans ht) t 1 1 hcut le_rfl le_rfl (by simp) (Nat.coprime_one_right _)
  have hlog := Real.log_pos (show (1:ℝ) < N by exact_mod_cast h1)
  have he : |discrepancy t| ≤ (t:ℝ) / (log t)^4 := by
    simpa only [Nat.modEq_one, ite_true, Nat.totient_one, Nat.cast_one, div_one, discrepancy,
      theta, PF.theta] using hs
  refine he.trans ?_
  rw [one_div, mul_comm, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact pow_le_pow_left₀ hlog.le (Real.log_le_log (by positivity) (Nat.cast_le.mpr ht)) _

private lemma log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x) / y ≤ log y - log x ∧ log y - log x ≤ (y-x) / x := by
  have hp := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have hq := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at hp
  rw [Real.log_div hy.ne' hx.ne'] at hq
  constructor
  · rw [sub_div, div_self hy.ne']
    linarith
  · rwa [sub_div, div_self hx.ne']

private def wt (t : ℕ) : ℝ := 1 / ((t:ℝ) * log t)
private def ll (t : ℕ) : ℝ := log (log t)

private lemma wt_nonneg (t : ℕ) : 0 ≤ wt t :=
  div_nonneg zero_le_one (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))

private lemma wt_gap {t : ℕ} (ht : 1 < t) :
    wt (t+1) ≤ ll (t+1) - ll t ∧ ll (t+1) - ll t ≤ wt t := by
  have hx : (1:ℝ) < t := by exact_mod_cast ht
  have hy : (1:ℝ) < (t:ℝ)+1 := by linarith
  have hu := Real.log_pos hx
  have hv := Real.log_pos hy
  have h := log_gap (zero_lt_one.trans hx) (zero_lt_one.trans hy)
  rw [add_sub_cancel_left] at h
  have g := log_gap hu hv
  unfold wt ll
  rw [Nat.cast_add_one, div_mul_eq_div_div, div_mul_eq_div_div]
  exact ⟨(div_le_div_of_nonneg_right h.1 hv.le).trans g.1,
    g.2.trans (div_le_div_of_nonneg_right h.2 hu.le)⟩

-- Carry the right endpoint discrepancy in the induction.
private lemma weighted_aux {N M : ℕ} (hN : 1 < N) (hNM : N ≤ M)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hE : ∀ t : ℕ, N ≤ t → |discrepancy t| ≤ δ * t) :
    |(∑ i ∈ Ioc N M, theta i * wt i) - (ll M - ll N) - discrepancy M * wt M| ≤
      wt N - wt M + δ * (ll M - ll N + 2 * N * wt N - M * wt M) := by
  induction M, hNM using Nat.le_induction with
  | base =>
    simp only [Ioc_self, sum_empty, sub_self, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (wt_nonneg N)]
    linarith only [mul_le_mul_of_nonneg_right (hE N le_rfl) (wt_nonneg N)]
  | succ t ht ih =>
    obtain ⟨ha,hb⟩ := wt_gap (hN.trans_le ht)
    have hm : 0 ≤ wt t - wt (t+1) := sub_nonneg.mpr (ha.trans hb)
    obtain ⟨hl,hu⟩ := abs_le.mp (hE t ht)
    have hl' := mul_le_mul_of_nonneg_right hl hm
    have hu' := mul_le_mul_of_nonneg_right hu hm
    have hd' := mul_le_mul_of_nonneg_left ha hd
    rw [sum_Ioc_succ_top ht, discrepancy_next, Nat.cast_add_one]
    obtain ⟨hi,hj⟩ := abs_le.mp ih
    exact abs_le.mpr ⟨by linarith only [hi,hl',hd',hb], by linarith only [hj,hu',hd',ha,hb]⟩

private lemma weighted {N M : ℕ} (hN : 1 < N) (hNM : N ≤ M)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hE : ∀ t : ℕ, N ≤ t → |discrepancy t| ≤ δ * t) :
    |(∑ i ∈ Ioc N M, theta i * wt i) - (ll M - ll N)| ≤
      wt N + δ * (ll M - ll N + 2 * N * wt N) := by
  have h := weighted_aux hN hNM hd hE
  have hm := wt_nonneg M
  have hE' := mul_le_mul_of_nonneg_right (hE M hNM) hm
  rw [← abs_of_nonneg hm] at hE'
  rw [← abs_mul, abs_of_nonneg hm] at hE'
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨hl',hu'⟩ := abs_le.mp hE'
  exact abs_le.mpr ⟨by linarith only [hm,hl,hl'], by linarith only [hm,hu,hu']⟩

private lemma prime_wt (t : ℕ) :
    (if t.Prime then 1 / (t:ℝ) else 0) = theta t * wt t := by
  unfold theta wt
  split_ifs with ht
  · have h : (1:ℝ) < t := by exact_mod_cast ht.one_lt
    have hl := Real.log_pos h
    have hp := zero_lt_one.trans h
    field_simp
  · simp

private lemma harmonic_bound {N M : ℕ} (hN : 1 < N) (hNM : N ≤ M)
    {δ : ℝ} (hd : 0 ≤ δ)
    (hE : ∀ t : ℕ, N ≤ t → |discrepancy t| ≤ δ * t) :
    |(∑ p ∈ (Icc N M).filter Nat.Prime, 1/(p:ℝ)) - (ll M - ll N)| ≤
      1 / (N:ℝ) + wt N + δ * (ll M - ll N + 2 * N * wt N) := by
  rw [sum_filter, Icc_eq_cons_Ioc hNM, sum_cons]
  have hsum : (∑ i ∈ Ioc N M, if i.Prime then 1 / (i:ℝ) else 0) =
      ∑ i ∈ Ioc N M, theta i * wt i := sum_congr rfl fun i _ => prime_wt i
  rw [hsum, add_sub_assoc, add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ (weighted hN hNM hd hE))
  split_ifs
  · exact le_of_eq (abs_of_nonneg (by positivity))
  · rw [abs_zero]
    positivity

private lemma ll_bound {N M : ℕ} (hN : 1 < N) (hNM : N ≤ M) (hm : M ≤ N^6) :
    ll M - ll N ≤ 5 := by
  have hx : (1:ℝ) < N := by exact_mod_cast hN
  have hy : (1:ℝ) < M := by exact_mod_cast hN.trans_le hNM
  have hu := Real.log_pos hx
  have hv := Real.log_pos hy
  have hlog := Real.log_le_log (zero_lt_one.trans hy)
    (show (M:ℝ) ≤ (N:ℝ)^6 by exact_mod_cast hm)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  refine (log_gap hu hv).2.trans ((div_le_iff₀ hu).mpr ?_)
  linarith only [hlog]

private lemma log_four_bound : ∀ᶠ N : ℕ in atTop, (log N)^4 ≤ (N:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop ((4:ℕ):ℝ)
    (show (0:ℝ) < 1 by norm_num)).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with N hN
  simpa only [Real.rpow_one, Real.rpow_natCast, Real.norm_of_nonneg (Nat.cast_nonneg N),
    Real.norm_of_nonneg (pow_nonneg (Real.log_natCast_nonneg N) 4), one_mul] using hN

private theorem sharp_harmonic :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, N ≤ M → M ≤ N^6 →
      |(∑ p ∈ (Icc N M).filter Nat.Prime, 1/(p:ℝ)) -
        (log (log M) - log (log N))| ≤ 1/(log N)^3 := by
  have hl : Tendsto (fun N : ℕ => log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, hl.eventually (eventually_ge_atTop 9),
    discrepancy_bound, log_four_bound] with N hN hL hE hc
  intro M hNM hm
  have hx : (1:ℝ) < N := by exact_mod_cast hN
  have hp := zero_lt_one.trans hx
  have hu := Real.log_pos hx
  have hL' : 1 ≤ log N := by linarith only [hL]
  have hw : wt N ≤ 1 / (N:ℝ) :=
    one_div_le_one_div_of_le hp (le_mul_of_one_le_right hp.le hL')
  have ha : (N:ℝ) * wt N ≤ 1 := by
    have he := mul_le_mul_of_nonneg_left hw hp.le
    rwa [mul_one_div, div_self hp.ne'] at he
  have hb := one_div_le_one_div_of_le (by positivity) hc
  have hd : 0 ≤ 1 / (log N)^4 := by positivity
  have hg : ll M - ll N + 2 * N * wt N ≤ 7 := by
    linarith only [ll_bound hN hNM hm, ha]
  refine (harmonic_bound hN hNM hd hE).trans ?_
  calc
    _ ≤ (1 / (log N)^4) * 9 := by
      linarith only [hw, hb, mul_le_mul_of_nonneg_left hg hd]
    _ ≤ (1 / (log N)^4) * log N := mul_le_mul_of_nonneg_left hL hd
    _ = 1 / (log N)^3 := by field_simp

private lemma window_bounds {n x : ℕ} (hx : x ∈ window n) :
    0 < n ∧ 0 < x ∧ n ≤ 4 * x ∧ x ≤ n := by
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hx
  unfold lo at hl
  unfold hi at hh
  omega

private lemma level_range {n x c : ℕ} (hx : x ∈ window n)
    (hc : small n ≤ c ∧ 4 * c ^ 2 ≤ n) :
    0 < c ∧ c ≤ x / c ∧ x / c ≤ c ^ 6 := by
  obtain ⟨_,_,hxl,hxu⟩ := window_bounds hx
  have hp : 0 < c := lt_of_lt_of_le (Nat.succ_pos _) hc.1
  have hn : n < small n ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) n
  refine ⟨hp, (Nat.le_div_iff_mul_le hp).mpr ?_, ?_⟩
  · rw [← pow_two]
    have := hc.2
    omega
  exact (Nat.div_le_self _ _).trans (hxu.trans (hn.le.trans
    ((Nat.pow_le_pow_left hc.1 3).trans (pow_le_pow_right₀ hp (by decide)))))

private def L (n : ℕ) := log n

private lemma late : Tendsto L typical atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left typical_le

private lemma nat_late : Tendsto (fun n : ℕ => n) typical atTop :=
  tendsto_id.mono_left typical_le

private lemma log_pos_late : ∀ᶠ n in typical, 0 < L n :=
  late.eventually (eventually_gt_atTop 0)

private lemma ratio_growth {u : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hu : Tendsto (fun n => u n / L n) typical (𝓝 a)) : Tendsto u typical atTop := by
  refine tendsto_atTop_mono' _ ?_ (late.const_mul_atTop (half_pos ha))
  filter_upwards [hu.eventually_const_lt (half_lt_self ha), log_pos_late] with n h hn
  exact ((lt_div_iff₀ hn).mp h).le

private lemma log_growth {c : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (hc : Tendsto (fun n => log (c n) / L n) typical (𝓝 a)) :
    Tendsto c typical atTop := by
  have ht := Real.tendsto_exp_atTop.comp (ratio_growth ha hc)
  refine tendsto_natCast_atTop_iff.mp (ht.congr' ?_)
  filter_upwards [(ratio_growth ha hc).eventually (eventually_gt_atTop 0)] with n h
  exact Real.exp_log (lt_of_lt_of_le h (Real.log_le_self (Nat.cast_nonneg _)))

private lemma inverse_small {c : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (hc : Tendsto (fun n => log (c n) / L n) typical (𝓝 a)) :
    Tendsto (fun n => L n / (c n:ℝ)) typical (𝓝 0) := by
  have hdiv : Tendsto (fun n => log (c n) / (c n:ℝ)) typical (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp (log_growth ha hc))
  have h := hdiv.div hc ha.ne'
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [(ratio_growth ha hc).eventually (eventually_gt_atTop 0), log_pos_late]
    with n hx hl
  simp only [Pi.div_apply]
  field_simp

private lemma round_gap {c : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (hc : Tendsto (fun n => log (c n) / L n) typical (𝓝 a))
    {v u : ℕ → ℝ}
    (hr : ∀ᶠ n in typical, (c n:ℝ) ≤ v n ∧ v n ≤ u n ∧ u n ≤ v n + 1) :
    Tendsto (fun n => L n * (log (u n) - log (v n))) typical (𝓝 0) := by
  refine tendsto_const_nhds.squeeze' (inverse_small ha hc) ?_ ?_
  · filter_upwards [hr, log_pos_late, (log_growth ha hc).eventually (eventually_gt_atTop 0)]
      with n hn ht hp
    have hv : 0 < v n := lt_of_lt_of_le (by exact_mod_cast hp) hn.1
    exact mul_nonneg ht.le (sub_nonneg.mpr (Real.log_le_log hv hn.2.1))
  filter_upwards [hr, log_pos_late, (log_growth ha hc).eventually (eventually_gt_atTop 0)]
    with n hn ht hp
  obtain ⟨hcv,hvu,hu⟩ := hn
  have hv : 0 < v n := lt_of_lt_of_le (by exact_mod_cast hp) hcv
  calc
    _ ≤ L n * ((u n - v n) / v n) :=
      mul_le_mul_of_nonneg_left (log_gap hv (hv.trans_le hvu)).2 ht.le
    _ ≤ L n * (1 / (c n:ℝ)) := by
      have hp' : (0:ℝ) < c n := by exact_mod_cast hp
      gcongr
      linarith
    _ = _ := by ring

private lemma scale_stable {u v : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto (fun n => u n / L n) typical (𝓝 a))
    (hd : Tendsto (fun n => L n * (v n - u n)) typical (𝓝 b)) :
    Tendsto (fun n => v n / L n) typical (𝓝 a) := by
  have h := hu.add ((hd.div_atTop late).div_atTop late)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [log_pos_late] with n hl
  field_simp
  ring

private lemma second_gap {u v : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hu : Tendsto (fun n => u n / L n) typical (𝓝 a))
    (hv : Tendsto (fun n => v n / L n) typical (𝓝 a))
    (hd : Tendsto (fun n => L n * (v n - u n)) typical (𝓝 1)) :
    Tendsto (fun n => (L n)^2 * (log (v n) - log (u n))) typical (𝓝 (1 / a)) := by
  have hp := (ratio_growth ha hu).eventually (eventually_gt_atTop 0)
  have hq := (ratio_growth ha hv).eventually (eventually_gt_atTop 0)
  refine (hd.div hv ha.ne').squeeze' (hd.div hu ha.ne') ?_ ?_
  · filter_upwards [hp,hq,log_pos_late] with n hn hm ht
    calc
      _ = (L n)^2 * ((v n - u n) / v n) := by simp only [Pi.div_apply]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_gap hn hm).1 (sq_nonneg _)
  filter_upwards [hp,hq,log_pos_late] with n hn hm ht
  calc
    _ ≤ (L n)^2 * ((v n - u n) / u n) :=
      mul_le_mul_of_nonneg_left (log_gap hn hm).2 (sq_nonneg _)
    _ = _ := by simp only [Pi.div_apply]; field_simp

private def fits (c : ℕ → ℕ) :=
  ∀ᶠ n in typical, small n ≤ c n ∧ 4 * c n ^ 2 ≤ n

private lemma arg_scale {x : ℕ → ℕ} (hx : ∀ᶠ n in typical, x n ∈ window n) :
    Tendsto (fun n => log (x n) / L n) typical (𝓝 1) := by
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := log 4)).div_atTop late)
  rw [sub_zero] at hl
  refine hl.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [hx, log_pos_late] with n hn ht
    obtain ⟨h₁,h₂,h₃,_⟩ := window_bounds hn
    have h := Real.log_le_log (by positivity : (0:ℝ) < n)
      (by exact_mod_cast h₃ : (n:ℝ) ≤ 4 * x n)
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    rw [le_div_iff₀ ht, sub_mul, div_mul_cancel₀ _ ht.ne', one_mul]
    unfold L
    linarith
  filter_upwards [hx, log_pos_late] with n hn ht
  obtain ⟨_,h₂,_,h₄⟩ := window_bounds hn
  rw [div_le_iff₀ ht, one_mul]
  exact Real.log_le_log (by positivity) (Nat.cast_le.mpr h₄)

private def hiLog (x c : ℕ → ℕ) (n : ℕ) := log (x n / c n : ℕ)

private lemma high_round {x c : ℕ → ℕ} {a : ℝ}
    (hx : ∀ᶠ n in typical, x n ∈ window n) (hc : fits c)
    (ha : 0 < a) (hs : Tendsto (fun n => log (c n) / L n) typical (𝓝 a)) :
    Tendsto (fun n => L n * ((log (x n) - log (c n)) - hiLog x c n)) typical (𝓝 0) := by
  have hr : ∀ᶠ n in typical, (c n:ℝ) ≤ ((x n / c n : ℕ):ℝ) ∧
      ((x n / c n : ℕ):ℝ) ≤ (x n:ℝ) / c n ∧
      (x n:ℝ) / c n ≤ ((x n / c n : ℕ):ℝ) + 1 := by
    filter_upwards [hx,hc] with n hn h
    obtain ⟨hp,hc',_⟩ := level_range hn h
    have hp' : (0:ℝ) < c n := by exact_mod_cast hp
    rw [le_div_iff₀ hp', div_le_iff₀ hp', add_mul, one_mul]
    exact ⟨Nat.cast_le.mpr hc', by exact_mod_cast Nat.div_mul_le_self (x n) (c n),
      by exact_mod_cast (Nat.lt_div_mul_add (a := x n) hp).le⟩
  refine (round_gap ha hs hr).congr' ?_
  filter_upwards [hx,hc] with n hn h
  have hp := (level_range hn h).1
  have hq := (window_bounds hn).2.1
  rw [Real.log_div (by positivity) (by positivity)]
  rfl

private lemma high_scale {x c : ℕ → ℕ} {a : ℝ}
    (hx : ∀ᶠ n in typical, x n ∈ window n) (hc : fits c)
    (ha : 0 < a) (hs : Tendsto (fun n => log (c n) / L n) typical (𝓝 a)) :
    Tendsto (fun n => hiLog x c n / L n) typical (𝓝 (1-a)) := by
  apply scale_stable (u := fun n => log (x n) - log (c n)) (b := 0)
  · simpa only [sub_div] using (arg_scale hx).sub hs
  simpa only [neg_zero, ← mul_neg, neg_sub] using (high_round hx hc ha hs).neg

private lemma tiny_error {x c : ℕ → ℕ} {a : ℝ}
    (hx : ∀ᶠ n in typical, x n ∈ window n) (hc : fits c)
    (ha : 0 < a) (hs : Tendsto (fun n => log (c n) / L n) typical (𝓝 a)) :
    Tendsto (fun n => (L n)^2 * (coeff (c n) (x n) -
      (log (hiLog x c n) - log (log (c n))))) typical (𝓝 0) := by
  have hz := ((hs.inv₀ ha.ne').pow 2).div_atTop (ratio_growth ha hs)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hz
  filter_upwards [hx,hc,(log_growth ha hs).eventually sharp_harmonic] with n hn h hh
  obtain ⟨_,h₁,h₂⟩ := level_range hn h
  rw [Function.comp_apply, abs_mul, abs_of_nonneg (sq_nonneg _), inv_div]
  refine (mul_le_mul_of_nonneg_left (hh _ h₁ h₂) (sq_nonneg _)).trans_eq ?_
  ring

private lemma coeff_gap {x c d : ℕ → ℕ} {a : ℝ}
    (hx : ∀ᶠ n in typical, x n ∈ window n) (hc : fits c) (hd : fits d)
    (ha : 0 < a) (ha' : a < 1)
    (hs : Tendsto (fun n => log (c n) / L n) typical (𝓝 a))
    (ht : Tendsto (fun n => log (d n) / L n) typical (𝓝 a))
    (hg : Tendsto (fun n => L n * (log (d n) - log (c n))) typical (𝓝 1)) :
    Tendsto (fun n => (L n)^2 * (coeff (c n) (x n) - coeff (d n) (x n)))
      typical (𝓝 (1/(a*(1-a)))) := by
  have hl := second_gap ha hs ht hg
  have hr : Tendsto (fun n => L n * (hiLog x c n - hiLog x d n)) typical (𝓝 1) := by
    have h := (hg.add (high_round hx hd ha ht)).sub (high_round hx hc ha hs)
    rw [add_zero, sub_zero] at h
    exact h.congr' (Eventually.of_forall fun n => by ring)
  have hu := second_gap (sub_pos.mpr ha') (high_scale hx hd ha ht) (high_scale hx hc ha hs) hr
  have hh := ((hu.add hl).add (tiny_error hx hc ha hs)).sub (tiny_error hx hd ha ht)
  rw [add_zero, sub_zero, show 1/(1-a) + 1/a = 1/(a*(1-a)) by
    have := sub_pos.mpr ha'
    field_simp
    ring] at hh
  exact hh.congr' (Eventually.of_forall fun n => by ring)

private lemma limited {p : ℕ → ℕ} {a B : ℝ}
    (hp : ∀ᶠ n in typical, |log (p n) - a * L n| ≤ B) :
    Tendsto (fun n => log (p n) / L n) typical (𝓝 a) := by
  have hl := (tendsto_const_nhds (x := a)).sub ((tendsto_const_nhds (x := B)).div_atTop late)
  have hu := (tendsto_const_nhds (x := a)).add ((tendsto_const_nhds (x := B)).div_atTop late)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  refine hl.squeeze' hu ?_ ?_
  · filter_upwards [hp,log_pos_late] with n hn ht
    rw [le_div_iff₀ ht, sub_mul, div_mul_cancel₀ _ ht.ne']
    linarith only [(abs_le.mp hn).1]
  filter_upwards [hp,log_pos_late] with n hn ht
  rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
  linarith only [(abs_le.mp hn).2]

private lemma small_scale : Tendsto (fun n => log (small n) / L n) typical (𝓝 (1/3)) := by
  refine limited (B := log 2) ?_
  filter_upwards [nat_late.eventually (eventually_ge_atTop 1),log_pos_late] with n hn ht
  let v := 1/3 * L n
  have hv : 0 ≤ v := by unfold v; positivity
  have hs : (small n:ℝ) = (⌊exp v⌋₊ : ℝ) + 1 := by
    rw [small_level n hn, level, add_zero, Nat.cast_add, Nat.cast_one]
    rfl
  have h₁ : exp v ≤ (small n:ℝ) := hs.symm ▸ (Nat.lt_floor_add_one (exp v)).le
  have h₂ : (small n:ℝ) ≤ 2 * exp v := by
    rw [hs]
    linarith only [Nat.floor_le (Real.exp_pos v).le, Real.one_le_exp_iff.mpr hv]
  have hl := Real.log_le_log (Real.exp_pos v) h₁
  have hu := Real.log_le_log ((Real.exp_pos v).trans_le h₁) h₂
  rw [Real.log_exp] at hl
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hu
  change |log (small n) - v| ≤ log 2
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

private lemma small_coeff {x : ℕ → ℕ} (hx : ∀ᶠ n in typical, x n ∈ window n) :
    Tendsto (fun n => coeff (small n) (x n)) typical (𝓝 (log 2)) := by
  have hc : fits small := small_adm.2.filter_mono typical_le
  have ha : (0:ℝ) < 1/3 := by norm_num
  have ht := ((high_scale hx hc ha small_scale).div small_scale ha.ne').log
    (by norm_num : (1 - 1/3 : ℝ) / (1/3) ≠ 0)
  rw [show (1 - 1/3 : ℝ) / (1/3) = 2 by norm_num] at ht
  have hh := ht.add (((tiny_error hx hc ha small_scale).div_atTop late).div_atTop late)
  rw [add_zero] at hh
  have hu := ratio_growth (show (0:ℝ) < 1 - 1/3 by norm_num) (high_scale hx hc ha small_scale)
  refine hh.congr' ?_
  filter_upwards [log_pos_late, hu.eventually (eventually_gt_atTop 0),
    (ratio_growth ha small_scale).eventually (eventually_gt_atTop 0)] with n hl h₁ h₂
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hl.ne', Real.log_div h₁.ne' h₂.ne']
  field_simp
  ring

private lemma mass_lower : Many := by
  apply FB.prime_many
  apply FB.unweight
  apply FB.uniform_of_fixed FB.sig _ FB.main_floor
  exact FB.gold_fixed (FB.prime_fourier FB.geometric FB.gap (FB.prime_major FB.ram_mean)
    FB.phi_bound) FB.ram_energy (FB.pair_main FB.gap FB.geometric FB.cap_small FB.cap_mono)

private lemma pc_pos : ∀ᶠ n in typical, 0 < pc n := by
  filter_upwards [mass_lower,nat_late.eventually (eventually_gt_atTop 0)] with n hn hp
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  by_contra! he
  have ht : pc n = 0 := le_antisymm he (Nat.cast_nonneg _)
  rw [ht, mul_zero, zero_mul] at hn
  exact hx.not_ge hn

private lemma average (f : ℕ → ℕ → ℝ) {a : ℝ}
    (h : ∀ x : ℕ → ℕ, (∀ᶠ n in typical, x n ∈ window n) →
      Tendsto (fun n => f n (x n)) typical (𝓝 a)) :
    Tendsto (fun n => (∑ i ∈ pairs n, f n i) / pc n) typical (𝓝 a) := by
  have sel : ∀ n : ℕ, ∃ x, 0 < pc n → x ∈ pairs n ∧
      ∀ i ∈ pairs n, |f n i - a| ≤ |f n x - a| := by
    intro n
    by_cases hp : 0 < pc n
    · have he : (pairs n).Nonempty := card_pos.mp (Nat.cast_pos.mp hp)
      obtain ⟨x,hx,hm⟩ := exists_max_image (pairs n) (fun i => |f n i - a|) he
      exact ⟨x,fun _ => ⟨hx,hm⟩⟩
    exact ⟨0,fun h' => (hp h').elim⟩
  choose x hx using sel
  have ht := h x (pc_pos.mono fun n hn => (mem_filter.mp (hx n hn).1).1)
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε hε
  filter_upwards [pc_pos,ht ε hε] with n hp hlt
  rw [Real.dist_eq] at hlt ⊢
  refine lt_of_le_of_lt ?_ hlt
  calc
    _ = |(∑ i ∈ pairs n, (f n i - a)) / pc n| := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
        show ((pairs n).card:ℝ) = pc n from rfl, mul_div_cancel_left₀ _ hp.ne']
    _ ≤ |f n (x n) - a| := by
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa only [nsmul_eq_mul, pc] using sum_le_card_nsmul (pairs n)
        (fun i => |f n i - a|) |f n (x n) - a| (hx n hp).2

private lemma error_limit {c : ℕ → ℕ} (hc : fits c) :
    Tendsto (fun n => (L n)^2 * (FB.count n (c n) - model n (c n)) / pc n)
      typical (𝓝 0) := by
  let d := fun n => if small n ≤ c n ∧ 4 * c n ^ 2 ≤ n then c n else small n
  have hd : ∀ᶠ n : ℕ in atTop, small n ≤ d n ∧ 4*(d n)^2 ≤ n := by
    filter_upwards [small_adm.2] with n hn
    unfold d
    split
    · assumption
    exact hn
  have hr := scaled mass_lower d (varying (fixed_res (gen_smooth gen_major gen_minor)) hd)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hr (ε/2) (half_pos hε),pc_pos,hc] with n hn hp he
  rw [show d n = c n from ite_eq_left he] at hn
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hp]
  exact lt_of_le_of_lt ((div_le_iff₀ hp).mpr hn) (half_lt_self hε)

private lemma row_limit :
    Tendsto (fun n => FB.count n (small n) / pc n) typical (𝓝 (1+log 2)) := by
  have h := average (fun n x => 1 + coeff (small n) x) (a := 1 + log 2)
    (fun _ hx => (tendsto_const_nhds (x := (1:ℝ))).add (small_coeff hx))
  have he := error_limit (c := small) (small_adm.2.filter_mono typical_le)
  have hg := h.add ((he.div_atTop late).div_atTop late)
  rw [add_zero] at hg
  refine hg.congr' ?_
  filter_upwards [log_pos_late,pc_pos] with n hl hp
  change model n (small n) / pc n + (L n)^2 *
    (FB.count n (small n) - model n (small n)) / pc n / L n / L n = _
  field_simp
  ring

private lemma window_limit {c d : ℕ → ℕ} (hc : fits c) (hd : fits d)
    (hs : Tendsto (fun n => log (c n) / L n) typical (𝓝 center))
    (ht : Tendsto (fun n => log (d n) / L n) typical (𝓝 center))
    (hg : Tendsto (fun n => L n * (log (d n) - log (c n))) typical (𝓝 1)) :
    Tendsto (fun n => (L n)^2 * (FB.count n (c n) - FB.count n (d n)) /
        FB.count n (small n)) typical (𝓝 (1 / ((1 + log 2) * center * (1-center)))) := by
  have ha : 0 < center := by linarith [center_lo]
  have hb : center < 1 := by linarith [center_hi]
  have h := average (fun n x => (L n)^2 * (coeff (c n) x - coeff (d n) x))
    (a := 1/(center*(1-center))) (fun _ hx => coeff_gap hx hc hd ha hb hs ht hg)
  have hne : 0 < 1 + log 2 := by linarith [Real.log_two_gt_d9]
  have hh := ((h.add (error_limit hc)).sub (error_limit hd)).div row_limit hne.ne'
  rw [add_zero,sub_zero,show 1/(center*(1-center))/(1 + log 2) =
      1 / ((1 + log 2) * center * (1-center)) by
        have := sub_pos.mpr hb
        field_simp] at hh
  refine hh.congr' ?_
  filter_upwards [pc_pos] with n hp
  have hsum : (∑ x ∈ pairs n, (L n)^2 * (coeff (c n) x - coeff (d n) x)) =
      (L n)^2 * (model n (c n) - model n (d n)) := by
    unfold model
    rw [← sum_sub_distrib, ← mul_sum]
    simp only [add_sub_add_left_eq_sub]
  simp only [Pi.div_apply]
  rw [hsum, ← add_div, ← sub_div, div_div_div_cancel_right₀ hp.ne']
  congr 1
  ring

private def qWin (n : ℕ) := (range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
private abbrev qRough (n x : ℕ) : Prop :=
  ∀ p ∈ Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
private def qR (n : ℕ) := (qWin n).filter fun q => Nat.Prime q ∧ qRough n (n-q)
private def qD (n : ℕ) := (qR n).filter fun q => ¬ Nat.Prime (n-q)
private def qBelow (n c : ℕ) := (qD n).filter fun q => (n-q).minFac < c
private theorem qWin_bounds {n q : ℕ} (hq : q ∈ qWin n) :
    q < n ∧ n < 2*q ∧ 4*q ≤ 3*n := by
  simpa only [qWin, mem_filter, mem_range] using hq

private theorem qRough_iff {n x : ℕ} (hx : 2 ≤ x) (hxn : x ≤ n) :
    qRough n x ↔ small n ≤ x.minFac := by
  unfold small
  constructor
  · intro hr
    have hp := Nat.minFac_prime (n := x) (by omega)
    have hm := (Nat.minFac_le (n := x) (by omega)).trans hxn
    by_contra h
    exact hr x.minFac (mem_Icc.mpr ⟨hp.two_le, hm⟩) hp
      ((Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mp (by omega)) (Nat.minFac_dvd x)
  · intro hr p _ hp hpn hpx
    have h₁ := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hpn
    have h₂ := Nat.minFac_le_of_dvd hp.two_le hpx
    omega

private theorem qR_mem {n q : ℕ} (hn : 8 ≤ n) :
    q ∈ qR n ↔ q ∈ qWin n ∧ q.Prime ∧ small n ≤ (n-q).minFac := by
  rw [qR, mem_filter]
  refine and_congr_right fun hq => and_congr_right fun _ => ?_
  have hw := qWin_bounds hq
  exact qRough_iff (by omega) (by omega)

private theorem qCount {n c : ℕ} (hn : 8 ≤ n) (hc : small n ≤ c) :
    count n c = (((qR n).filter fun q => c ≤ (n-q).minFac).card : ℝ) := by
  unfold count
  congr 1
  refine card_bij' (fun x _ => n-x) (fun q _ => n-q) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hw,hp,hm⟩ := mem_filter.mp hx
    simp only [window, mem_Ioc, lo, hi] at hw
    rw [mem_filter, qR_mem hn, Nat.sub_sub_self (by omega : x ≤ n)]
    refine ⟨⟨?_,hp,hc.trans hm⟩,hm⟩
    simp only [qWin, mem_filter, mem_range]
    omega
  · intro q hq
    obtain ⟨hR,hm⟩ := mem_filter.mp hq
    obtain ⟨hw,hp,_⟩ := (qR_mem hn).mp hR
    have hb := qWin_bounds hw
    rw [mem_filter, Nat.sub_sub_self (by omega : q ≤ n)]
    refine ⟨?_,hp,hm⟩
    simp only [window, mem_Ioc, lo, hi]
    omega
  · intro x hx
    have hw := (mem_filter.mp hx).1
    simp only [window, mem_Ioc, lo, hi] at hw
    omega
  · intro q hq
    have hw := qWin_bounds (((qR_mem hn).mp (mem_filter.mp hq).1).1)
    omega

private theorem qCount_small {n : ℕ} (hn : 8 ≤ n) :
    count n (small n) = ((qR n).card : ℝ) := by
  rw [qCount hn le_rfl, filter_eq_self.mpr]
  exact fun _ hq => ((qR_mem hn).mp hq).2.2

private theorem qDeleted {n c : ℕ} (hc : 4 * c^2 ≤ n) :
    ((qR n).filter fun q => ¬ c ≤ (n-q).minFac) = qBelow n c := by
  ext q
  simp only [qBelow, qD, mem_filter, not_le]
  constructor
  · rintro ⟨hq,hm⟩
    refine ⟨⟨hq,?_⟩,hm⟩
    intro hp
    have hw := qWin_bounds (mem_filter.mp hq).1
    rw [hp.minFac_eq] at hm
    have hsq : c ≤ c^2 := by nlinarith [Nat.zero_le c]
    omega
  · exact fun h => ⟨h.1.1,h.2⟩

private def valid (n p : ℕ) : Prop :=
  0 < (qR n).card ∧ p ∈ Icc 2 n ∧ Nat.Prime p ∧
  4 * (qBelow n p).card < (qR n).card ∧
  (qR n).card ≤ 4 * ((qD n).filter fun q => (n-q).minFac ≤ p).card

private def close (β : ℝ) (n p : ℕ) : Prop :=
  |log n * (log p / log n - center) - β| ≤ 1

private lemma select_prime :
    ∃ β : ℝ, ∃ p : ℕ → ℕ, ∀ᶠ n in typical, valid n (p n) ∧ close β n (p n) := by
  obtain ⟨β,hβ⟩ := Conjectures.TriangleLogSaving.Fb13
  let ok := fun n => ∃ p, valid n p ∧ close β n p
  have hev : ∀ᶠ n in typical, ok n := by
    apply (typical_iff _).mpr
    intro η hη
    obtain ⟨N,_,hg⟩ := hβ 1 η zero_lt_one hη
    filter_upwards [eventually_ge_atTop N] with X hX
    refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) ((hg X hX).trans_le ?_)
    · intro n hn
      obtain ⟨he,hn⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨he,?_⟩
      rintro ⟨hr,p,hi,hp,hl,hu,h⟩
      exact hn ⟨p,⟨card_pos.mpr hr,hi,hp,hl,hu⟩,h⟩
    have hcard := card_filter_le (Ico X (2*X)) Even
    rw [Nat.card_Ico] at hcard
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hcard.trans (by omega))) hη.le
  have sel : ∀ n, ∃ p, ok n → valid n p ∧ close β n p := by
    intro n
    by_cases hn : ok n
    · obtain ⟨p,hp⟩ := hn
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose p hp using sel
  exact ⟨β,p,hev.mono fun n h => hp n h⟩

private def firstCut (p : ℕ → ℕ) (n : ℕ) := p n + 1
private def lastCut (p : ℕ → ℕ) (n : ℕ) := ⌊exp (log (p n) + 1 / L n)⌋₊ + 1

private lemma close_bounds {n p : ℕ} {β : ℝ} (hl : 0 < L n) (h : close β n p) :
    center * L n + (β-1) ≤ log p ∧ log p ≤ center * L n + (β+1) := by
  change |L n * (log p / L n - center) - β| ≤ 1 at h
  rw [mul_sub, mul_div_cancel₀ _ hl.ne',abs_le] at h
  constructor <;> linarith

private lemma order_cut {p : ℕ → ℕ} {n : ℕ} (hp : 0 < p n) (hl : 0 < L n) :
    firstCut p n ≤ lastCut p n := by
  unfold firstCut lastCut
  apply Nat.add_le_add_right
  apply Nat.le_floor
  exact (Real.log_le_iff_le_exp (by positivity)).mp (le_add_of_nonneg_right (by positivity))

private lemma good_cuts {p : ℕ → ℕ} {β : ℝ}
    (h : ∀ᶠ n in typical, valid n (p n) ∧ close β n (p n)) :
    fits (firstCut p) ∧ fits (lastCut p) := by
  suffices hi : ∀ᶠ n in typical, small n ≤ firstCut p n ∧
      firstCut p n ≤ lastCut p n ∧ 4 * lastCut p n ^ 2 ≤ n from
    ⟨hi.mono fun n hn => ⟨hn.1, le_trans (Nat.mul_le_mul_left 4
      (Nat.pow_le_pow_left hn.2.1 2)) hn.2.2⟩,
     hi.mono fun n hn => ⟨hn.1.trans hn.2.1,hn.2.2⟩⟩
  filter_upwards [h,late.eventually (eventually_ge_atTop 1),
    (level_adm (β-1)).2.filter_mono typical_le, (level_adm (β+2)).2.filter_mono typical_le]
    with n hn hl ha hb
  have ht := zero_lt_one.trans_le hl
  have hp := hn.1.2.2.1.pos
  obtain ⟨h₁,h₂⟩ := close_bounds ht hn.2
  have hu : lastCut p n ≤ level center (β+2) n := by
    apply Nat.add_le_add_right
    apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    change log (p n) + 1/L n ≤ center * L n + (β+2)
    linarith only [h₂, (div_le_one ht).mpr hl]
  refine ⟨ha.1.trans ?_,order_cut hp ht, le_trans (Nat.mul_le_mul_left 4
    (Nat.pow_le_pow_left hu 2)) hb.2⟩
  apply Nat.add_le_add_right
  exact Nat.floor_le_of_le ((Real.le_log_iff_exp_le (by positivity)).mp h₁)

private lemma cut_logs {p : ℕ → ℕ} {β : ℝ}
    (h : ∀ᶠ n in typical, valid n (p n) ∧ close β n (p n)) :
    Tendsto (fun n => log (firstCut p n) / L n) typical (𝓝 center) ∧
    Tendsto (fun n => log (lastCut p n) / L n) typical (𝓝 center) ∧
    Tendsto (fun n => L n * (log (lastCut p n) - log (firstCut p n))) typical (𝓝 1) := by
  have ha : 0 < center := by linarith [center_lo]
  have hs : Tendsto (fun n => log (p n) / L n) typical (𝓝 center) := by
    refine limited (B := |β| + 1) ?_
    filter_upwards [h,log_pos_late] with n hn hl
    obtain ⟨h₁,h₂⟩ := close_bounds hl hn.2
    rw [abs_le]
    constructor <;> linarith [le_abs_self β,neg_le_abs β]
  have hfirst : Tendsto (fun n => L n * (log (firstCut p n) - log (p n))) typical (𝓝 0) := by
    refine round_gap ha hs ?_
    filter_upwards with n
    simp [firstCut]
  let u := fun n => exp (log (p n) + 1 / L n)
  have hr : Tendsto (fun n => L n * (log (lastCut p n) - log (u n))) typical (𝓝 0) := by
    refine round_gap ha hs ?_
    filter_upwards [h,log_pos_late] with n hn hl
    have hp := hn.1.2.2.1.pos
    have hle : (p n:ℝ) ≤ u n :=
      (Real.log_le_iff_le_exp (by positivity)).mp (le_add_of_nonneg_right (by positivity))
    rw [lastCut, Nat.cast_add, Nat.cast_one]
    exact ⟨hle,(Nat.lt_floor_add_one _).le, add_le_add_left (Nat.floor_le (Real.exp_pos _).le) 1⟩
  have hlast : Tendsto (fun n => L n * (log (lastCut p n) - log (p n))) typical (𝓝 1) := by
    have ht := hr.add_const 1
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [log_pos_late] with n hl
    unfold u
    rw [Real.log_exp]
    field_simp
    ring
  refine ⟨scale_stable hs hfirst,scale_stable hs hlast,?_⟩
  have hg := hlast.sub hfirst
  rw [sub_zero] at hg
  exact hg.congr' (Eventually.of_forall fun n => by ring)

private def bandRows (n p : ℕ) :=
  (qD n).filter fun q => p < (n-q).minFac ∧ log (((n-q).minFac:ℝ)/p) ≤ 1/L n

private lemma drop_count {n c : ℕ} (hn : 8 ≤ n)
    (hc : small n ≤ c) (hu : 4*c^2 ≤ n) :
    FB.count n c + (qBelow n c).card = ((qR n).card:ℝ) := by
  have h := card_filter_add_card_filter_not (s := qR n) (fun q => c ≤ (n-q).minFac)
  rw [qDeleted hu] at h
  rw [qCount hn hc]
  exact_mod_cast h

private lemma band_count {p : ℕ → ℕ} {n : ℕ} (hn : 8 ≤ n) (hp : 0 < p n)
    (hl : 0 < L n) (hc : small n ≤ firstCut p n) (hd : 4*(lastCut p n)^2 ≤ n) :
    FB.count n (firstCut p n) - FB.count n (lastCut p n) = (bandRows n (p n)).card := by
  have ho : firstCut p n ≤ lastCut p n := order_cut hp hl
  have sub : qBelow n (firstCut p n) ⊆ qBelow n (lastCut p n) :=
    monotone_filter_right _ (fun _ _ hq => hq.trans_le ho)
  have he : bandRows n (p n) = qBelow n (lastCut p n) \ qBelow n (firstCut p n) := by
    ext q
    have hm : 0 < (n-q).minFac := Nat.minFac_pos _
    have ha : (n-q).minFac < lastCut p n ↔ log (((n-q).minFac:ℝ)/p n) ≤ 1/L n := by
      rw [Real.log_div (by positivity) (by positivity),sub_le_iff_le_add',lastCut,
        Nat.lt_succ_iff,Nat.le_floor_iff (Real.exp_pos _).le,
        Real.log_le_iff_le_exp (by positivity)]
    rw [Finset.mem_sdiff, bandRows, qBelow, qBelow, Finset.mem_filter,
      Finset.mem_filter, Finset.mem_filter, ha, firstCut, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hq,hp',hu⟩
      exact ⟨⟨hq,hu⟩,fun ht => hp'.not_ge ht.2⟩
    · rintro ⟨⟨hq,hu⟩,ht⟩
      exact ⟨hq,lt_of_not_ge fun h' => ht ⟨hq,h'⟩,hu⟩
  rw [he,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub)]
  linarith only [drop_count hn hc ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ho 2)).trans hd),
    drop_count hn (hc.trans ho) hd]

end EAWindow
end

open EAWindow FB Filter Finset
open scoped Topology

theorem tlsMainea04 :
open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let R := fun n => (win n).filter fun q => Nat.Prime q ∧ rough n (n-q)
let D := fun n => (R n).filter fun q => ¬ Nat.Prime (n-q)
let s := 1/(1+2*Real.exp (-((1+Real.log 2)/4)))
let good := fun (ε : ℝ) (n : ℕ) =>
 let r := (R n).card
 let L := Real.log n
 0 < r ∧ ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧
  4*((D n).filter fun q => (n-q).minFac < p).card < r ∧
  r ≤ 4*((D n).filter fun q => (n-q).minFac ≤ p).card ∧
  let B := (D n).filter fun q => p < (n-q).minFac ∧
   Real.log (((n-q).minFac:ℝ)/p) ≤ 1/L
  |L^2*B.card/r - 1/((1+Real.log 2)*s*(1-s))| ≤ ε
∀ ε η : ℝ, 0 < ε → 0 < η → ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
 (((Finset.Ico X (2*X)).filter fun n => Even n ∧ ¬ good ε n).card:ℝ) < η*X := by
  classical
  intro win rough R D s good ε η hε hη
  obtain ⟨β,p,hp⟩ := select_prime
  obtain ⟨hc,hd⟩ := good_cuts hp
  obtain ⟨h₁,h₂,h₃⟩ := cut_logs hp
  have ht := window_limit hc hd h₁ h₂ h₃
  have he : ∀ᶠ n in typical, good ε n := by
    filter_upwards [hp, hc, hd, log_pos_late, nat_late.eventually (eventually_ge_atTop 8),
      Metric.tendsto_nhds.mp ht ε hε] with n hn ch dh hl h8 hv
    obtain ⟨hr,hi,hpr,hlo,hhi⟩ := hn.1
    refine ⟨hr,p n,hi,hpr,hlo,hhi,?_⟩
    rw [Real.dist_eq, band_count h8 hpr.pos hl ch.1 dh.2, qCount_small h8] at hv
    exact hv.le
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((typical_iff _).mp he η hη)
  refine ⟨max 1025 N, le_max_left _ _, ?_⟩
  intro X hX
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_))
    (hN X ((le_max_right _ _).trans hX))
  intro n hn
  simp only [ev, Finset.mem_filter] at hn ⊢
  exact ⟨⟨hn.1, hn.2.1⟩, hn.2.2⟩



theorem Conjectures.TriangleLogSaving.Ea04 : (open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let R := fun n => (win n).filter fun q => Nat.Prime q ∧ rough n (n-q)
let D := fun n => (R n).filter fun q => ¬ Nat.Prime (n-q)
let s := 1/(1+2*Real.exp (-((1+Real.log 2)/4)))
let good := fun (ε : ℝ) (n : ℕ) =>
 let r := (R n).card
 let L := Real.log n
 0 < r ∧ ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧
  4*((D n).filter fun q => (n-q).minFac < p).card < r ∧
  r ≤ 4*((D n).filter fun q => (n-q).minFac ≤ p).card ∧
  let B := (D n).filter fun q => p < (n-q).minFac ∧
   Real.log (((n-q).minFac:ℝ)/p) ≤ 1/L
  |L^2*B.card/r - 1/((1+Real.log 2)*s*(1-s))| ≤ ε
∀ ε η : ℝ, 0 < ε → 0 < η → ∃ X₀ : ℕ, 1025 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
 (((Finset.Ico X (2*X)).filter fun n => Even n ∧ ¬ good ε n).card:ℝ) < η*X) := by
  exact tlsMainea04
