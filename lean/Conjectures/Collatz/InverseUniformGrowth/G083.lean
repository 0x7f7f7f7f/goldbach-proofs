import Conjectures.Collatz.InverseUniformGrowth.G073
section
 



noncomputable section

namespace Ternary.Critical.Sparse.Pair

open Filter Finset Real
open scoped Topology

variable {j m r : ℕ} {σ L C θ : ℝ} {t : Target}


 
theorem attained_two (σ L : ℝ) (j : ℕ) :
    ∃ u : Target, u.val % 9 = 2 ∧ ∀ t : Target, t.val % 9 = 2 → F σ L j t ≤ F σ L j u := by
  let S := (parents (j+1)).filter fun t => t.val % 9 = 2
  have hcong (t : Target) : (parent (j+1) t).val % 9 = t.val % 9 :=
    (Int.ModEq.of_dvd (show (9:ℤ) ∣ 3^(j+1+1) from
      pow_dvd_pow (3:ℤ) (show 2 ≤ j+1+1 by omega)) (parent_congr _ t)).eq
  have hm (t : Target) (ht : t.val % 9 = 2) : parent (j+1) t ∈ S :=
    mem_filter.mpr ⟨parent_mem _ _,(hcong t).trans ht⟩
  have hs : S.Nonempty := ⟨_,hm ⟨2,by decide⟩ (by decide)⟩
  obtain ⟨u,hu,hmax⟩ := exists_max_image S (F σ L j) hs
  refine ⟨u,(mem_filter.mp hu).2,?_⟩
  intro t ht
  exact (F_periodic σ L j _ _ (parent_congr (j+1) t)).symm.le.trans (hmax _ (hm _ ht))

 
theorem contraction_two (hj : 1 ≤ j) (hC : 0 ≤ C) (hg : Gap σ L j) (hb : Bound σ L j C) :
    ∀ t : Target, t.val % 9 = 2 → F σ L (j+1) t ≤ (7/10:ℝ)*((49/50)*C) := by
  obtain ⟨u,hu,hm⟩ := attained_two σ L (j+1)
  obtain ⟨y,z,hy,hz,he⟩ := F_two σ L hj hu
  have hsum := pair_cost hj hC hg hb hy hz
  have h6 : (double^[6] u).val % 9 = 2 := by rw [double_iterate]; norm_num; omega
  have hle := hm _ h6
  intro t ht
  refine (hm t ht).trans ?_
  unfold q at he hsum
  linarith only [hle,hC,he,hsum]

theorem contract (hj : 1 ≤ j) (hC : 0 ≤ C)
    (hg : Gap σ L j) (hb : Bound σ L j C) :
    Bound σ L (j+1) ((49/50:ℝ)*C) := by
  have h2 := contraction_two hj hC hg hb
  refine ⟨h2,?_⟩
  intro t ht
  obtain ⟨x,_,he⟩ := F_eight σ L j ht
  have h4 : (double^[4] t).val % 9 = 2 := by rw [double_iterate]; norm_num; omega
  have h4' := h2 _ h4
  have h1 := hb.all hj hC x
  unfold q at he
  linarith only [he,hC,h1,h4']

 
theorem iterate (hm : 1 ≤ m) (hC : 0 ≤ C) (hb : Bound σ L m C)
    (hg : ∀ j, m ≤ j → j < m+r → Gap σ L j) :
    Bound σ L (m+r) ((49/50:ℝ)^r*C) := by
  induction r with
  | zero => simpa only [Nat.add_zero,pow_zero,one_mul] using hb
  | succ r ih =>
    rw [Nat.add_succ,pow_succ',mul_assoc]
    exact contract (by omega) (by positivity) (hg (m+r) (by omega) (by omega))
      (ih fun j hl hu => hg j hl (by omega))


 
theorem finite_bound (hm : 1 ≤ m) (hC : 0 ≤ C) (hf : ∀ t, F σ L m t ≤ C)
    (hg : ∀ j, m ≤ j → j < m+r → Gap σ L j) :
    ∀ t : Target, F σ L (m+r) t ≤ (49/50:ℝ)^r * ((10/7)*C) := by
  have hb : Bound σ L m ((10/7)*C) := by
    constructor <;> intro t _ <;> linarith only [hf t,hC]
  have h := iterate hm (by positivity) hb hg
  exact h.all (by omega) (by positivity)

 
theorem two_sided_finite (hm : 1 ≤ m) (hL : 0 ≤ L) (hc : ∀ t, W m t ≤ C)
    (hg : ∀ j, m ≤ j → j < m+r → Gap 1 L j ∧ Gap (-1) L j) (t : Target) :
    |W (m+r+1) t - W (m+r) t| ≤
      L*W (m+r) t + (49/50:ℝ)^r*((10/7)*(C*B m)) := by
  have hC := (W_pos m t).le.trans (hc t)
  have h0 := mul_nonneg hC (B_nonneg m)
  have hh (x : Target) :
      F 1 L m x ≤ C * B m ∧ F (-1) L m x ≤ C * B m := by
    have h := (W_step m x).trans (mul_le_mul_of_nonneg_left (hc x) (B_nonneg m))
    obtain ⟨hu,hl⟩ := abs_sub_le_iff.mp h
    unfold F
    constructor <;> linarith only [hu,hl,mul_nonneg hL (W_pos m x).le]
  have hu := finite_bound hm h0 (fun x => (hh x).1) (fun j h h' => (hg j h h').1) t
  have hl := finite_bound hm h0 (fun x => (hh x).2) (fun j h h' => (hg j h h').2) t
  unfold F at hu hl
  exact abs_sub_le_iff.mpr ⟨by linarith only [hu],by linarith only [hl]⟩


 
theorem one_block {A : ℝ} (hθ : 0 ≤ θ) (hm : 1 ≤ m) (ha : 0 < A)
    (hl : ∀ t, A ≤ W (m+r) t) (hu : ∀ t, W m t ≤ C)
    (hg : ∀ j, m ≤ j → j < m+r →
      Gap 1 (θ*B j) j ∧ Gap (-1) (θ*B j) j) :
    B (m+r) ≤ (θ + (49/50:ℝ)^r * ((10/7)*(C/A))) * B m := by
  obtain ⟨u,he⟩ := B_attained (m+r)
  have hC := (W_pos _ _).le.trans (hu u)
  have hi (j) (hj : m ≤ j) : θ*B j ≤ θ*B m :=
    mul_le_mul_of_nonneg_left (B_antitone hj) hθ
  have h := two_sided_finite (r := r) hm (mul_nonneg hθ (B_nonneg _)) hu
    (fun j hj hr => ⟨(hg j hj hr).1.weaken (hi j hj),(hg j hj hr).2.weaken (hi j hj)⟩) u
  rw [he,delta_abs,div_le_iff₀ (W_pos _ _)]
  have hbm := B_nonneg m
  have ht := mul_le_mul_of_nonneg_left (hl u)
    (show 0 ≤ (49/50:ℝ)^r*((10/7)*(C/A))*B m by positivity)
  rw [show (49/50:ℝ)^r*((10/7)*(C/A))*B m*A =
    (49/50:ℝ)^r*((10/7)*(C*B m)) by field_simp] at ht
  linarith only [h,ht]

end Ternary.Critical.Sparse.Pair
end
end

section
 



noncomputable section

namespace Ternary.Critical.Sparse.Pair

open Filter Finset Real
open scoped Topology

variable {j m r : ℕ} {σ L C θ : ℝ} {t : Target}


 
def Across (θ : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, Gap 1 (θ * B j) j ∧ Gap (-1) (θ * B j) j



 
private theorem sampled {v : ℝ} (hθ : 0 ≤ θ) (hv : θ < v)
    (hg : Across θ) (K : ℕ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, B (21*(K*n)) ≤ v^K * B (20*(K*n)) := by
  obtain ⟨c,hc0,hcp,hcl⟩ := exists_pow_btwn (n := 42*K) (by omega)
    (show (1:ℝ) < 50/49 by norm_num) (by norm_num)
  have hc : 1 < c := by
    by_contra! hh
    exact hcp.not_ge (pow_le_one₀ hc0.le hh)
  have hsmall : (49/50:ℝ)*c^(42*K) < 1 := by linarith only [hcl]
  have hp : 0 < (49/50:ℝ)*c^(42*K) := by positivity
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hsmall).mul_const (10/7:ℝ)
  rw [zero_mul] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (W_uniform_growth (inv_pos.mpr hc0) (inv_lt_one_of_one_lt₀ hc) hc)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_ge_atTop 1,
    ht.eventually (gt_mem_nhds (sub_pos.mpr hv))] with n hn hm hn1 he
  change ((49/50:ℝ)*c^(42*K))^n * (10/7) < v-θ at he
  let h := 21*(K*n)
  have hs : θ + (49/50:ℝ)^n * ((10/7)*(c^h/(c⁻¹)^h)) ≤ v := by
    rw [inv_pow,div_inv_eq_mul,← pow_add,show h+h = 42*K*n by unfold h; ring,pow_mul]
    rw [mul_pow] at he
    linarith only [he]
  have hn' : n ≤ K*n := Nat.le_mul_of_pos_left n hK
  have chain (i : ℕ) (hi : i ≤ K) :
      B (20*(K*n)+i*n) ≤ v^i * B (20*(K*n)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      let b := 20*(K*n)+i*n
      have hz := Nat.mul_le_mul_right n hi
      rw [Nat.succ_mul] at hz
      have hb : b+n ≤ h := by unfold b h; omega
      have hnb : n ≤ b := by unfold b; omega
      have hl (u : Target) : (c⁻¹)^h ≤ W (b+n) u := by
        refine le_trans ?_ (hN (b+n) (by omega) u).1
        exact pow_le_pow_of_le_one (inv_pos.mpr hc0).le (inv_lt_one_of_one_lt₀ hc).le hb
      have hu (u : Target) : W b u ≤ c^h :=
        (hN b (by omega) u).2.trans (pow_le_pow_right₀ hc.le (show b ≤ h by omega))
      have hstep := one_block (m := b) (r := n) hθ (by omega) (pow_pos (inv_pos.mpr hc0) h)
        hl hu (fun j hj _ => hM j (by omega))
      rw [Nat.succ_mul i n, ← Nat.add_assoc, pow_succ', mul_assoc v (v^i)]
      refine hstep.trans ((mul_le_mul_of_nonneg_right hs (B_nonneg b)).trans ?_)
      exact mul_le_mul_of_nonneg_left (ih (by omega)) (hθ.trans hv.le)
  simpa only [show 20*(K*n)+K*n = 21*(K*n) by ring] using chain K le_rfl

private theorem extend_samples {K : ℕ} (hK : 0 < K)
    (hs : Summable (fun n : ℕ => B (K*n))) : Summable B := by
  have hsum (n : ℕ) :
      ∑ i ∈ range (K*n), B i ≤ (K:ℝ) * ∑ i ∈ range n, B (K*i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,sum_range_add,sum_range_succ,mul_add]
      apply add_le_add ih
      have he := sum_le_sum (s := range K) (fun i _ => B_antitone (Nat.le_add_right (K*n) i))
      simpa only [sum_const,card_range,nsmul_eq_mul] using he
  apply summable_of_sum_le (c := (K:ℝ) * ∑' n, B (K*n)) B_nonneg
  intro s
  let N := s.sup id + 1
  have hn : N ≤ K*N := Nat.le_mul_of_pos_left N hK
  have sub : s ⊆ range (K*N) := by
    intro i hi
    have hle : i ≤ s.sup id := le_sup (f := id) hi
    rw [mem_range]
    unfold N at *
    omega
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => B_nonneg _)).trans
    ((hsum N).trans ?_)
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ => B_nonneg _))
    (Nat.cast_nonneg K)

theorem summable_of_gap (hθ : 0 ≤ θ) (ht : θ < 1) (hg : Across θ) : Summable B := by
  obtain ⟨v,hv,hv1⟩ := exists_between ht
  have hv0 := hθ.trans hv.le
  obtain ⟨K,hK,hs⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hv0 hv1).eventually
      (gt_mem_nhds (show (0:ℝ) < 23/25 by norm_num)))).exists
  apply extend_samples (K := K) hK
  refine summable_of_window_contraction (fun _ _ h => B_antitone (Nat.mul_le_mul_left K h))
    (fun _ => B_nonneg _) ?_
  filter_upwards [sampled hθ hv hg K hK] with n hn
  rw [show K*(21*n) = 21*(K*n) by ring,show K*(20*n) = 20*(K*n) by ring]
  exact hn.trans (mul_le_mul_of_nonneg_right hs.le (B_nonneg _))

theorem countBounds_of_gap (hθ : 0 ≤ θ) (ht : θ < 1) (hg : Across θ) :
    CountBounds :=
  mean_iff_countBounds.mp (mean_bounds_of_summable (summable_of_gap hθ ht hg))

theorem countStar_of_pair
    (h : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ᶠ j : ℕ in atTop,
      Gap 1 (θ * B j) j ∧ Gap (-1) (θ * B j) j) :
    ∃ a b : ℝ, 0 < a ∧ ∀ k : ℕ, ∀ t : ℤ, ¬3 ∣ t →
      a*(4/3:ℝ)^k ≤ (ApplegateLagarias.countStar k t : ℝ) ∧
      (ApplegateLagarias.countStar k t : ℝ) ≤ b*(4/3:ℝ)^k := by
  obtain ⟨θ,hθ,ht,hg⟩ := h
  exact count_iff_multiplicative.mp (countBounds_of_gap hθ ht hg)


 
theorem gap_iff_delta (σ L : ℝ) (j : ℕ) :
    Gap σ L j ↔ ∀ (y : Target) (hy : y.val % 9 = 8),
      σ * delta j y ≤ L ∨ σ * delta j (mate y hy) ≤ L := by
  have he (t : Target) : F σ L j t ≤ 0 ↔ σ * delta j t ≤ L := by
    have hp := W_pos j t
    rw [delta,div_sub_one hp.ne',← mul_div_assoc,div_le_iff₀ hp,F,sub_nonpos]
  simp only [Gap,he]


 
def Obstruction (θ : ℝ) (j : ℕ) (y : Target) (hy : y.val % 9 = 8) : Prop :=
  (θ*B j < delta j y ∧ θ*B j < delta j (mate y hy)) ∨
  (delta j y < -(θ*B j) ∧ delta j (mate y hy) < -(θ*B j))

theorem no_obstruction_iff (θ : ℝ) (j : ℕ) :
    (∀ y : Target, ∀ hy : y.val % 9 = 8, ¬ Obstruction θ j y hy) ↔
      Gap 1 (θ*B j) j ∧ Gap (-1) (θ*B j) j := by
  rw [gap_iff_delta,gap_iff_delta]
  constructor
  · intro h
    constructor
    · intro y hy
      by_contra! hh
      exact h y hy (Or.inl (by simpa only [one_mul] using hh))
    · intro y hy
      by_contra! hh
      exact h y hy (Or.inr ⟨by linarith only [hh.1],by linarith only [hh.2]⟩)
  · rintro ⟨hp,hn⟩ y hy h
    rcases h with h|h
    · rcases hp y hy with h1|h2 <;> linarith
    · rcases hn y hy with h1|h2 <;> linarith

 
def Clear (θ : ℝ) (j : ℕ) : Prop :=
  ∀ y ∈ parents (j+1), ∀ hy : y.val % 9 = 8, ¬ Obstruction θ j y hy

theorem clear_iff (θ : ℝ) (j : ℕ) :
    Clear θ j ↔ Gap 1 (θ*B j) j ∧ Gap (-1) (θ*B j) j := by
  rw [← no_obstruction_iff]
  constructor
  · intro h y hy
    let u := parent (j+1) y
    have he : u.val ≡ y.val [ZMOD (3:ℤ)^(j+2)] := parent_congr _ _
    have hu : u.val % 9 = 8 := (Int.ModEq.of_dvd (show (9:ℤ) ∣ 3^(j+2) from
      pow_dvd_pow (3:ℤ) (show 2 ≤ j+2 by omega)) he).eq.trans hy
    have hm : (mate u hu).val ≡ (mate y hy).val [ZMOD (3:ℤ)^(j+2)] :=
      (he.mul_left 2).add_right 1
    have hh := h u (parent_mem _ _) hu
    unfold Obstruction at *
    rwa [delta_periodic j _ _ he,delta_periodic j _ _ hm] at hh
  · exact fun h y _ hy => h y hy

theorem across_iff_clear (θ : ℝ) :
    Across θ ↔ ∀ᶠ j : ℕ in atTop, Clear θ j := by
  simp only [Across,clear_iff]


 
theorem frequent_pairs_of_not_countBounds (h : ¬CountBounds) (hθ : 0 ≤ θ) (ht : θ < 1) :
    ∃ᶠ j : ℕ in atTop, ∃ y ∈ parents (j+1), ∃ hy : y.val % 9 = 8, Obstruction θ j y hy := by
  intro he
  apply h
  refine countBounds_of_gap hθ ht ((across_iff_clear _).mpr ?_)
  filter_upwards [he] with j hj
  exact fun y hmem hy hbad => hj ⟨y,hmem,hy,hbad⟩


 
theorem geometric_step (hθ : 0 ≤ θ) (ht : θ < 1) (hg : Across θ) :
    ∃ r : ℕ, 0 < r ∧ ∃ v : ℝ, 0 < v ∧ v < 1 ∧
      ∀ᶠ m : ℕ in atTop, B (m+r) ≤ v * B m := by
  obtain ⟨a,b,ha,hh⟩ := mean_bounds_of_summable (summable_of_gap hθ ht hg)
  have hb : 0 < b := (hh 0).upper_pos ha
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 49/50)
    (by norm_num)).mul_const ((10/7)*(b/a))
  rw [zero_mul] at hlim
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hlim.eventually (gt_mem_nhds (sub_pos.mpr ht)))).exists
  change (49/50:ℝ)^r * ((10/7)*(b/a)) < 1-θ at hr'
  refine ⟨r,hr,θ + (49/50:ℝ)^r*((10/7)*(b/a)),by positivity,by linarith only [hr'],?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1] with m hm hm1
  exact one_block hθ hm1 ha (fun t => (hh (m+r) t).1) (fun t => (hh m t).2)
    (fun j hj _ => hM j (by omega))

 
theorem paired_conclusion (hθ : 0 ≤ θ) (ht : θ < 1) (hg : Across θ) :
    CountBounds ∧ ∃ (a b : ℝ) (f : Weight), 0 < a ∧ Between a b f ∧ UniformLimit f ∧
      TernaryContinuous f ∧ P f = f ∧ Q f = f := by
  have hs := summable_of_gap hθ ht hg
  obtain ⟨a,b,ha,h⟩ := mean_bounds_of_summable hs
  obtain ⟨f,hf⟩ := exists_uniform_limit hs
  have hbox : Between a b f := by
    intro t
    exact ⟨ge_of_tendsto (hf.pointwise t) (Eventually.of_forall fun n => (h n t).1),
      le_of_tendsto (hf.pointwise t) (Eventually.of_forall fun n => (h n t).2)⟩
  exact ⟨countBounds_of_gap hθ ht hg,a,b,f,ha,hbox,hf,hf.continuous,hf.fixed,
    Q_fixed_of_P (hbox.nonneg ha.le) hf.fixed⟩

end Ternary.Critical.Sparse.Pair
end
end

section
 



noncomputable section

namespace Ternary.Sync

open Critical Critical.Sparse Filter Finset Real
open scoped Topology


 
theorem summable_of_forced {E : ℕ → ℝ} (he : Summable E)
    {d : ℕ} (hd : 1 ≤ d) {ρ C : ℝ} (hr : ρ < 1)
    (hc : ∀ m, B (m+d) ≤ ρ * B m + C * E m) : Summable B := by
  have hs := (he.mul_left C).abs
  let U := (∑ j ∈ range d, B j) + ∑' j, |C * E j|
  have hbound (N : ℕ) : ∑ j ∈ range N, B j ≤ U / (1-ρ) := by
    have hb : ∑ j ∈ range N, B j ≤ ∑ j ∈ range (d+N), B j :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
        (fun _ _ _ => B_nonneg _)
    rw [sum_range_add] at hb
    have ht (j : ℕ) : B (d+j) ≤ ρ * B j + |C * E j| := by
      rw [Nat.add_comm d j]
      exact (hc j).trans (add_le_add le_rfl (le_abs_self _))
    have hu := sum_le_sum (s := range N) (fun j _ => ht j)
    rw [sum_add_distrib,← mul_sum] at hu
    have hw : ∑ j ∈ range N, |C * E j| ≤ ∑' j, |C * E j| :=
      hs.sum_le_tsum _ (fun _ _ => abs_nonneg _)
    rw [le_div_iff₀ (sub_pos.mpr hr)]
    unfold U
    linarith only [hb,hu,hw]
  refine summable_of_sum_le (c := U/(1-ρ)) B_nonneg ?_
  intro S
  have hS : S ⊆ range (S.sup id+d) := by
    intro i hi
    have h : i ≤ S.sup id := le_sup (f := id) hi
    rw [mem_range]
    omega
  exact (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => B_nonneg _)).trans (hbound _)

 
theorem summable_of_eventually_forced {E : ℕ → ℝ} (he : Summable E)
    {d : ℕ} (hd : 1 ≤ d) {ρ C : ℝ} (hr : ρ < 1)
    (hc : ∀ᶠ m : ℕ in atTop, B (m+d) ≤ ρ * B m + C * E m) : Summable B := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  let e (m : ℕ) := if m < N then B (m+d) - ρ * B m else C * E m
  have hs : Summable e := by
    apply (he.mul_left C).congr_atTop
    filter_upwards [eventually_ge_atTop N] with m hm
    simp [e,not_lt.mpr hm]
  refine summable_of_forced hs hd (C := 1) hr ?_
  intro m
  rw [one_mul]
  unfold e
  split
  · linarith
  next hm => exact hN m (le_of_not_gt hm)

theorem countBounds_of_forced {E : ℕ → ℝ} (he : Summable E)
    {d : ℕ} (hd : 1 ≤ d) {ρ C : ℝ} (hr : ρ < 1)
    (hc : ∀ᶠ m : ℕ in atTop, B (m+d) ≤ ρ * B m + C * E m) : CountBounds :=
  mean_iff_countBounds.mp (mean_bounds_of_summable (summable_of_eventually_forced he hd hr hc))


 
theorem forced_vanish {A : ℕ → ℕ → ℝ} {d : ℕ} {ρ K : ℝ}
    (hr0 : 0 ≤ ρ) (hr : ρ < 1) (hk : ∀ m l, A m l ≤ K)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∀ l : ℕ, A (m+d) l ≤ ρ * A m l + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, A m l < ε := by
  intro ε hε
  have hδ := mul_pos (sub_pos.mpr hr) (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc _ hδ)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).mul_const K
  rw [zero_mul] at ht
  obtain ⟨r,hr'⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  change ρ^r * K < ε/2 at hr'
  have hest (k : ℕ) : ∀ m ≥ N+d*k, ∀ l, A m l ≤ ρ^k*K + ε/2 := by
    induction k with
    | zero =>
      intro m _ l
      rw [pow_zero,one_mul]
      exact (hk m l).trans (le_add_of_nonneg_right (half_pos hε).le)
    | succ k ih =>
      intro m hm l
      rw [Nat.mul_succ] at hm
      have h := hN (m-d) (by omega) l
      rw [Nat.sub_add_cancel (by omega : d ≤ m)] at h
      have hh := mul_le_mul_of_nonneg_left (ih (m-d) (by omega) l) hr0
      rw [pow_succ]
      linarith only [h,hh]
  filter_upwards [eventually_ge_atTop (N+d*r)] with m hm
  exact fun l => (hest r m hm l).trans_lt (by linarith only [hr'])


 
theorem uniform_of_vanishing {A : ℕ → ℕ → ℝ} {H : ℝ}
    (hh : ∀ m t, W m t ≤ H)
    (ha : ∀ m l t, |W (m+l) t - W m t| ≤ A m l * W m t)
    (hv : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ l : ℕ, A m l < ε) :
    ∃ f : Weight, UniformLimit f := by
  have hp : 0 < H := (W_pos 0 ⟨1,by decide⟩).trans_le (hh _ _)
  have hc (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t : Target, dist (W m t) (W n t) < ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hv _ (div_pos hε hp))
    have hu (m n : ℕ) (hm : N ≤ m) (hn : m ≤ n) (t : Target) :
        dist (W n t) (W m t) < ε := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Real.dist_eq]
      calc
        _ ≤ A m l * W m t := ha _ _ _
        _ < ε/H * W m t := mul_lt_mul_of_pos_right (hN m hm l) (W_pos m t)
        _ ≤ ε/H * H := mul_le_mul_of_nonneg_left (hh _ _) (div_pos hε hp).le
        _ = ε := div_mul_cancel₀ _ hp.ne'
    refine ⟨N,?_⟩
    intro m hm n hn t
    rcases le_total m n with h|h
    · rw [dist_comm]; exact hu m n hm h t
    · exact hu n m hn h t
  have hseq (t : Target) : CauchySeq (fun m : ℕ => W m t) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hc ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn t⟩
  choose f hf using fun t => cauchySeq_tendsto_of_complete (hseq t)
  refine ⟨f,?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hc _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro t
  rw [← Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  have ht : Tendsto (fun m => dist (W n t) (W m t)) atTop (𝓝 (dist (W n t) (f t))) :=
    tendsto_const_nhds.dist (hf t)
  exact le_of_tendsto ht ((eventually_ge_atTop N).mono fun m hm => (hN n hn m hm t).le)


 
theorem uniform_of_forced {A : ℕ → ℕ → ℝ} {E : ℕ → ℝ}
    (he : Tendsto E atTop (𝓝 0)) {d : ℕ} {ρ C K H : ℝ}
    (hr0 : 0 ≤ ρ) (hr : ρ < 1) (hk : ∀ m l, A m l ≤ K) (hh : ∀ m t, W m t ≤ H)
    (ha : ∀ m l t, |W (m+l) t - W m t| ≤ A m l * W m t)
    (hc : ∀ᶠ m : ℕ in atTop, ∀ l, A (m+d) l ≤ ρ * A m l + C * E m) :
    ∃ f : Weight, UniformLimit f := by
  apply uniform_of_vanishing hh ha
  apply forced_vanish (d := d) hr0 hr hk
  intro ε hε
  have ht := he.const_mul C
  rw [mul_zero] at ht
  filter_upwards [hc,ht.eventually (gt_mem_nhds hε)] with m hm hu
  exact fun l => (hm l).trans (add_le_add le_rfl hu.le)

end Ternary.Sync
end
end
