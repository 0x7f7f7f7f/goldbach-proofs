import Mathlib

open Finset

/-- On the arc used here the chord is at least a quarter of the arc length. -/
private lemma zz_chord (x : ℝ) (hx : |x| ≤ 21/5) :
    |x| ≤ 4 * ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ := by
  have hp := Real.pi_gt_three
  have hlo : (1:ℝ) / 2 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hhi : 2 / Real.pi ≤ (2:ℝ)/3 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith
  have hs : |x| / 8 ≤ Real.sin (|x| / 2) := by
    by_cases h : |x| / 2 ≤ Real.pi / 2
    · apply le_trans _ (Real.mul_le_sin (by positivity) h)
      nlinarith [abs_nonneg x]
    · have hy : 0 ≤ Real.pi - |x| / 2 := by linarith
      have ht := Real.mul_le_sin hy (by linarith)
      rw [Real.sin_pi_sub, mul_sub, div_mul_cancel₀ _ Real.pi_pos.ne'] at ht
      nlinarith [abs_nonneg x]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hs ⊢
    linarith [le_abs_self (2 * Real.sin (x / 2))]
  · simp only [abs_of_nonpos h, neg_div, Real.sin_neg] at hs
    rw [abs_of_nonpos h]
    linarith [neg_le_abs (2 * Real.sin (x / 2))]

private noncomputable def zh_phase (m : ℕ) (a b : ℝ) (p : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((b + (m:ℝ)*a*Real.log p:ℝ):ℂ))

private noncomputable def zh_dist (m : ℕ) (a b : ℝ) (p : ℕ) : ℝ :=
  ‖1 - zh_phase m a b p‖

private def zh_box (P m p : ℕ) : ℕ := 2*m*p / P

/-- Each box has phase width at most three. -/
private lemma zh_sep {P m p q : ℕ} (hP : 1 ≤ P)
    (hp : p ∈ Ico P (2*P)) (hq : q ∈ Ico P (2*P)) (hpq : p ≤ q)
    (hh : zh_box P m p = zh_box P m q)
    (a b : ℝ) (ha : 4 ≤ |a|) (ha' : |a| ≤ 6) :
    (m:ℝ) * ((q:ℝ) - p) ≤ 2*(P:ℝ)*(zh_dist m a b p + zh_dist m a b q) := by
  obtain ⟨hpl, hpu⟩ := mem_Ico.mp hp
  obtain ⟨hql, hqu⟩ := mem_Ico.mp hq
  have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have pq : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have pP : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hr : 2*m*q < 2*m*p + P := by
    unfold zh_box at hh
    have hu : 2*m*q < (2*m*p / P + 1)*P :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < P)).mp (by omega)
    rw [add_mul, one_mul] at hu
    exact lt_of_lt_of_le hu (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  have hr' : 2*(m:ℝ)*q < 2*(m:ℝ)*p + P := by exact_mod_cast hr
  let l := Real.log (q:ℝ) - Real.log (p:ℝ)
  have hl : 0 ≤ l := sub_nonneg.mpr (Real.log_le_log pp (by exact_mod_cast hpq))
  have hml : (m:ℝ) * l ≤ 1/2 := by
    have e := Real.log_le_sub_one_of_pos (div_pos pq pp)
    rw [Real.log_div pq.ne' pp.ne'] at e
    apply le_trans (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg m))
    field_simp
    have hpl' : (P:ℝ) ≤ p := by exact_mod_cast hpl
    linarith
  have h1 : (q:ℝ) - p ≤ 2 * P * l := by
    have e := Real.one_sub_inv_le_log_of_pos (div_pos pq pp)
    rw [Real.log_div pq.ne' pp.ne', inv_div] at e
    calc
      _ = (q:ℝ) * (1 - (p:ℝ)/q) := by field_simp
      _ ≤ q * l := mul_le_mul_of_nonneg_left e pq.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show q ≤ 2*P by omega)) hl
  have h2 : 4*((m:ℝ)*l) ≤ |(m:ℝ)*a*l| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (Nat.cast_nonneg m)]
    nlinarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ (m:ℝ)*l by positivity)]
  have h3 := zz_chord ((m:ℝ)*a*l) (by
    rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (Nat.cast_nonneg m)]
    nlinarith [mul_le_mul_of_nonneg_right ha' (show 0 ≤ (m:ℝ)*l by positivity)])
  let z := zh_phase m a b
  have he : Complex.exp (Complex.I * (((m:ℝ)*a*l : ℝ):ℂ)) * z p = z q := by
    unfold z zh_phase l
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he' : ‖Complex.exp (Complex.I * (((m:ℝ)*a*l : ℝ):ℂ)) - 1‖ ≤
      ‖1-z p‖ + ‖1-z q‖ := by
    have hz : ‖z p‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    calc
      _ = ‖(Complex.exp (Complex.I * (((m:ℝ)*a*l : ℝ):ℂ)) - 1) * z p‖ := by
        rw [norm_mul, hz, mul_one]
      _ = ‖(1-z p)-(1-z q)‖ := by rw [sub_mul, he, one_mul]; congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have hu : (m:ℝ)*l ≤ ‖1-z p‖ + ‖1-z q‖ := by linarith
  calc
    _ ≤ m * (2 * (P:ℝ) * l) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
    _ = 2 * (P:ℝ) * (m*l) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (by positivity)

/-- A telescoping majorant for the reciprocal squares. -/
private lemma zz_series (n : ℕ) :
    ∑ j ∈ range n, 1 / ((j:ℝ)+1)^2 ≤ 2 := by
  have H (k : ℕ) : (∑ j ∈ range k, 1 / ((j:ℝ)+1)^2) + 2/((k:ℝ)+1) ≤ 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.cast_succ, add_assoc]
      apply le_trans _ ih
      apply add_le_add le_rfl
      have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
      field_simp
      nlinarith
  exact (le_add_of_nonneg_right (by positivity)).trans (H n)

private lemma zz_sum_aux (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f (s : Set ℕ)) :
    ∑ p ∈ s, 1 / ((f p:ℝ)+1)^2 ≤ 2 := by
  let T := s.image f
  have h : T ⊆ range (T.sup id + 1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (show id i ≤ T.sup id from le_sup (f := id) hi))
  rw [← sum_image (f := fun i : ℕ => 1 / ((i:ℝ)+1)^2) hf]
  exact le_trans (sum_le_sum_of_subset_of_nonneg h (by intros; positivity)) (zz_series _)

/-- At most two points of each distance from the chosen centre. -/
private lemma zz_sum (s : Finset ℕ) (r : ℕ) :
    ∑ p ∈ s, 1 / (((p-r+(r-p) : ℕ) : ℝ)+1)^2 ≤ 4 := by
  let f := fun p : ℕ => p - r + (r - p)
  have h1 := zz_sum_aux (s.filter (fun p => p ≤ r)) f (by
    intro p hp q hq he
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    unfold f at he
    omega)
  have h2 := zz_sum_aux (s.filter (fun p => ¬p ≤ r)) f (by
    intro p hp q hq he
    have := (mem_filter.mp hp).2
    have := (mem_filter.mp hq).2
    unfold f at he
    omega)
  rw [← sum_filter_add_sum_filter_not s (fun p => p ≤ r)]
  exact (add_le_add h1 h2).trans (by norm_num)

private lemma zh_fiber {P m j : ℕ} (hP : 1 ≤ P) (hm : 1 ≤ m)
    {a b : ℝ} (ha : 4 ≤ |a|) (ha' : |a| ≤ 6)
    (s : Finset ℕ) (hs : s ⊆ Ico P (2*P))
    (hf : ∀ p ∈ s, zh_box P m p = j)
    (hd : ∀ p ∈ s, (m:ℝ) ≤ 4*P*zh_dist m a b p) :
    ∑ p ∈ s, 1 / zh_dist m a b p ^ 2 ≤ 256 * (P:ℝ)^2 / (m:ℝ)^2 := by
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have pp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  rcases s.eq_empty_or_nonempty with he | he
  · rw [he, sum_empty]; positivity
  obtain ⟨r, hr, hmin⟩ := exists_min_image s (zh_dist m a b) he
  let k := fun p : ℕ => p - r + (r - p)
  have hpt (p : ℕ) (hp : p ∈ s) :
      1 / zh_dist m a b p ^ 2 ≤
        (64 * (P:ℝ)^2 / (m:ℝ)^2) * (1 / ((k p:ℝ)+1)^2) := by
    have h1 : (m:ℝ) * (k p:ℝ) ≤ 4*P*zh_dist m a b p := by
      have ht := mul_le_mul_of_nonneg_left (hmin _ hp) pp.le
      unfold k
      rcases le_total r p with he | he
      · rw [Nat.sub_eq_zero_of_le he, add_zero, Nat.cast_sub he]
        linarith only [ht, zh_sep hP (hs hr) (hs hp) he
          ((hf _ hr).trans (hf _ hp).symm) a b ha ha']
      · rw [Nat.sub_eq_zero_of_le he, zero_add, Nat.cast_sub he]
        linarith only [ht, zh_sep hP (hs hp) (hs hr) he
          ((hf _ hp).trans (hf _ hr).symm) a b ha ha']
    have h2 : (m:ℝ) * ((k p:ℝ)+1) ≤ 8*P*zh_dist m a b p :=
      by linarith only [h1, hd _ hp]
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    have hpos : 0 < zh_dist m a b p := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*(P:ℝ) by positivity) h
      linarith only [this, hd p hp, mp]
    field_simp
    nlinarith only [h3]
  calc
    _ ≤ ∑ p ∈ s, (64 * (P:ℝ)^2 / (m:ℝ)^2) * (1 / ((k p:ℝ)+1)^2) := sum_le_sum hpt
    _ = 64 * (P:ℝ)^2 / (m:ℝ)^2 * ∑ p ∈ s, 1/((k p:ℝ)+1)^2 := by rw [mul_sum]
    _ ≤ 64 * (P:ℝ)^2 / (m:ℝ)^2 * 4 := mul_le_mul_of_nonneg_left (zz_sum s r) (by positivity)
    _ = _ := by ring

private lemma zh_return (P : ℕ) (hP : 1 ≤ P) (a : ℝ) (M : ℕ) :
    ∃ m : ℕ, M ≤ m ∧ 1 ≤ m ∧ ∀ p ∈ Ico P (2*P), 4*(P:ℝ)*zh_dist m a 0 p < 1 := by
  let J := Ico P (2*P)
  let u : ℕ → ↥J → ℂ := fun j p => zh_phase j a 0 p.val
  have hu (j : ℕ) : u j ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro p
    exact le_of_eq (Complex.norm_exp_I_mul_ofReal _)
  obtain ⟨_, _, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hu
  have pp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (1/(4*P)) (by positivity)
  let t := N + φ N + M + 1
  have hNt : N ≤ t := by unfold t; omega
  have hφt : t ≤ φ t := hφ.id_le _
  have big : φ N + M + 1 ≤ φ t := by unfold t at hφt ⊢; omega
  refine ⟨φ t - φ N, by omega, by omega, ?_⟩
  intro p hp
  let i : ↥J := ⟨p,hp⟩
  have he : zh_phase (φ t - φ N) a 0 p * u (φ N) i = u (φ t) i := by
    change zh_phase (φ t - φ N) a 0 p * zh_phase (φ N) a 0 p = zh_phase (φ t) a 0 p
    unfold zh_phase
    rw [← Complex.exp_add, Nat.cast_sub (by omega : φ N ≤ φ t)]
    congr 1
    push_cast
    ring
  have hu' : ‖u (φ N) i‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hd : zh_dist (φ t - φ N) a 0 p < 1/(4*P) := by
    calc
      _ = ‖(1 - zh_phase (φ t - φ N) a 0 p) * u (φ N) i‖ := by
        rw [norm_mul, hu', mul_one]; rfl
      _ = ‖(u (φ N) - u (φ t)) i‖ := by rw [sub_mul, one_mul, he]; rfl
      _ ≤ ‖u (φ N) - u (φ t)‖ := norm_le_pi_norm _ _
      _ < _ := by simpa only [Function.comp_apply, dist_eq_norm] using hN N le_rfl t hNt
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < 4*(P:ℝ))).mp hd

theorem Conjectures.TriangleLogSaving.Zh07 : (∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ) (a : ℝ), 1 ≤ P → 4 ≤ |a| → |a| ≤ 6 →
let I₀ := Finset.Ico P (2*P)
let d := fun (m : ℕ) (b : ℝ) (p : ℕ) =>
  ‖1-Complex.exp (Complex.I * ((b + (m:ℝ)*a*Real.log p:ℝ):ℂ))‖
(∀ (m : ℕ) (b : ℝ), 1 ≤ m →
  let r := (min m P:ℝ)
  let E := I₀.filter (fun p => 4*(P:ℝ)*d m b p < r)
  (E.card:ℝ) ≤ C*r ∧
  r*(∑ p ∈ I₀ \ E, 1/(d m b p)^2) ≤ C*(P:ℝ)^2) ∧
(∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ 1 ≤ m ∧ ∀ p ∈ I₀, 4*(P:ℝ)*d m 0 p < 1)) := by
  refine ⟨1024, by norm_num, ?_⟩
  intro P a hP ha ha' J d
  refine ⟨?_, zh_return P hP a⟩
  intro m b hm r E
  have pp : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have mp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let D := zh_dist m a b
  have en (p : ℕ) (hp : p ∈ E) : 4*(P:ℝ)*D p < r := (mem_filter.mp hp).2
  have dn (p : ℕ) (hp : p ∈ J \ E) : r ≤ 4*(P:ℝ)*D p := by
    obtain ⟨h,hh⟩ := mem_sdiff.mp hp
    exact le_of_not_gt (fun ht => hh (mem_filter.mpr ⟨h,ht⟩))
  change (E.card:ℝ) ≤ 1024*r ∧
    r * (∑ p ∈ J \ E, 1/(D p)^2) ≤ 1024 * (P:ℝ)^2
  rcases le_total m P with hmp | hmp
  · have hr : r = (m:ℝ) := min_eq_left (by exact_mod_cast hmp)
    let f := zh_box P m
    have hf (p : ℕ) (hp : p ∈ J) : f p ∈ range (4*m) := by
      obtain ⟨_,hu⟩ := mem_Ico.mp hp
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < P)).mpr
      calc
        _ < 2*m*(2*P) := by exact Nat.mul_lt_mul_of_pos_left hu (by omega)
        _ = _ := by ring
    have un (p q : ℕ) (hp : p ∈ E) (hq : q ∈ E) (hlt : p < q)
        (he : f p = f q) : False := by
      have h := zh_sep hP (mem_filter.mp hp).1 (mem_filter.mp hq).1 hlt.le he a b ha ha'
      have h1 : (p:ℝ) + 1 ≤ q := by exact_mod_cast hlt
      have h2 : (m:ℝ) ≤ (m:ℝ) * ((q:ℝ)-p) := by nlinarith
      change (m:ℝ) * ((q:ℝ)-p) ≤ 2*(P:ℝ)*(D p + D q) at h
      linarith only [h, h2, en p hp, en q hq, hr]
    rw [hr]
    constructor
    · have hcard : E.card ≤ (range (4*m)).card := by
        apply card_le_card_of_injOn f (fun p hp => hf _ (mem_filter.mp hp).1)
        intro p hp q hq he
        rcases lt_trichotomy p q with hl | heq | hl
        · exact (un p q hp hq hl he).elim
        · exact heq
        · exact (un q p hq hp hl he.symm).elim
      rw [card_range] at hcard
      have h : (E.card:ℝ) ≤ 4*(m:ℝ) := by exact_mod_cast hcard
      linarith
    · have h' : ∀ i ∈ J \ E, f i ∈ range (4*m) :=
        fun i hi => hf i (mem_sdiff.mp hi).1
      rw [← sum_fiberwise_of_maps_to h' (fun p => 1 / (D p)^2)]
      calc
        _ ≤ (m:ℝ) * ∑ _j ∈ range (4*m), 256*(P:ℝ)^2 / (m:ℝ)^2 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum ?_) mp.le
          intro j _
          refine zh_fiber (j := j) (b := b) hP hm ha ha' _ ?_ ?_ ?_
          · intro p hp
            exact (mem_sdiff.mp (mem_filter.mp hp).1).1
          · exact fun p hp => (mem_filter.mp hp).2
          · intro p hp
            rw [← hr]
            exact dn p (mem_filter.mp hp).1
        _ = _ := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          field_simp
          ring
  · have hr : r = (P:ℝ) := min_eq_right (by exact_mod_cast hmp)
    have hcard : J.card = P := by
      change (Ico P (2*P)).card = P
      rw [Nat.card_Ico]
      omega
    rw [hr]
    constructor
    · have h : E.card ≤ P := (card_filter_le _ _).trans_eq hcard
      have h' : (E.card:ℝ) ≤ P := by exact_mod_cast h
      linarith
    · have hx : (J \ E).card ≤ P := (card_le_card sdiff_subset).trans_eq hcard
      have hs : (∑ p ∈ J \ E, 1 / (D p)^2) ≤ 16*(P:ℝ) := by
        calc
          _ ≤ ∑ _p ∈ J \ E, (16:ℝ) := by
            refine sum_le_sum ?_
            intro p hp
            have hd := dn p hp
            rw [hr] at hd
            have h4 : 1/4 ≤ D p := by
              apply le_of_mul_le_mul_left _ pp
              linarith
            have ht : 0 < D p := by linarith
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul]
            have h : ((J \ E).card:ℝ) ≤ P := by exact_mod_cast hx
            linarith
      nlinarith [mul_le_mul_of_nonneg_left hs pp.le]
