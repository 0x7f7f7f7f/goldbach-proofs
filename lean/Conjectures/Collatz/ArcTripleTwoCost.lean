import Mathlib

private theorem capWords : (by
  classical
  exact (let seg := fun (n : ℕ) (x a : ℕ → ℕ) =>
      (∀ i ≤ n, x i % 2 = 1) ∧
      (∀ i < n, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (s n H : ℕ) (x a : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℕ → ℝ),
      (∀ i < s, seg n (x i) (a i) ∧ x i n < 2 * 3 ^ n) →
      Set.InjOn (fun i => x i n) (Set.Iio s) →
      (∀ i < s, ∀ j < n, a i j ≤ H ∧
        (∀ t ∈ Finset.Icc 1 H, 0 ≤ w i j t) ∧
        (∑ t ∈ Finset.Icc 1 H, w i j t) ≤ 1) →
      (∀ i < s, ∀ l < s, ∀ j < n, (∀ r < j, a i r = a l r) →
        ∀ t ∈ Finset.Icc 1 H, w i j t = w l j t) →
      (∑ i ∈ Finset.range s, ∏ j ∈ Finset.range n, w i j (a i j)) ≤ 1)) := by
  classical
  dsimp only
  intro s n H x a w hseg hend hweights hbranch
  have hodd (i : ℕ) (hi : i < s) (k : ℕ) (hk : k ≤ n) :
      (x i k : ℤ) = 2 * ((x i k / 2 : ℕ) : ℤ) + 1 := by
    have ho := (hseg i hi).1.1 k hk
    have he : x i k = 2 * (x i k / 2) + 1 := by omega
    exact_mod_cast he
  have hstep (i : ℕ) (hi : i < s) (k : ℕ) (hk : k < n) :
      (2 : ℤ) ^ a i k * (x i (k + 1) : ℤ) = 3 * (x i k : ℤ) + 1 := by
    exact_mod_cast ((hseg i hi).1.2 k hk).2
  have hcop : IsCoprime (3 : ℤ) 2 := by
    refine ⟨1, -1, ?_⟩
    norm_num
  have hwordUnique (i l : ℕ) (hi : i < s) (hl : l < s)
      (hword : ∀ k < n, a i k = a l k) : i = l := by
    let d (k : ℕ) : ℤ := ((x i k / 2 : ℕ) : ℤ) - ((x l k / 2 : ℕ) : ℤ)
    have hdstep (k : ℕ) (hk : k < n) :
        (2 : ℤ) ^ a i k * d (k + 1) = 3 * d k := by
      have hL := hstep l hl k hk
      rw [← hword k hk] at hL
      have he :
          (2 : ℤ) ^ a i k * ((x i (k + 1) : ℤ) - (x l (k + 1) : ℤ)) =
            3 * ((x i k : ℤ) - (x l k : ℤ)) := by
        rw [mul_sub, hstep i hi k hk, hL]
        ring
      rw [hodd i hi (k + 1) (by omega), hodd l hl (k + 1) (by omega),
        hodd i hi k (by omega), hodd l hl k (by omega)] at he
      dsimp only [d]
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
      linear_combination he
    have hdiv (k : ℕ) (hk : k ≤ n) : (3 : ℤ) ^ k ∣ d k := by
      induction k with
      | zero => simp
      | succ k ih =>
          obtain ⟨q, hq⟩ := ih (by omega)
          have hc : IsCoprime ((3 : ℤ) ^ (k + 1)) ((2 : ℤ) ^ a i k) := hcop.pow
          apply hc.dvd_of_dvd_mul_left
          refine ⟨q, ?_⟩
          rw [hdstep k (by omega), hq, pow_succ]
          ring
    have hi' : x i n / 2 < 3 ^ n := by
      have hb := (hseg i hi).2
      omega
    have hl' : x l n / 2 < 3 ^ n := by
      have hb := (hseg l hl).2
      omega
    have habs : |d n| < (3 : ℤ) ^ n := by
      simpa only [d, Nat.cast_pow, Nat.cast_ofNat] using
        (Int.abs_sub_lt_of_lt_lt hl' hi')
    have hz := Int.eq_zero_of_abs_lt_dvd (hdiv n le_rfl) habs
    dsimp only [d] at hz
    apply hend (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hl)
    change x i n = x l n
    have hI := hodd i hi n le_rfl
    have hL := hodd l hl n le_rfl
    omega
  have hexp (i : ℕ) (hi : i < s) (j : ℕ) (hj : j < n) :
      a i j ∈ Finset.Icc 1 H := by
    have hp := ((hseg i hi).1.2 j hj).1
    exact Finset.mem_Icc.mpr ⟨by omega, (hweights i hi j hj).1⟩
  let mass (j i : ℕ) : ℝ := ∏ k ∈ Finset.Ico j n, w i k (a i k)
  have hmass (d : ℕ) : ∀ (j : ℕ), j + d = n → ∀ (S : Finset ℕ),
      (∀ i ∈ S, i < s) →
      (∀ i ∈ S, ∀ l ∈ S, ∀ r < j, a i r = a l r) →
      (∑ i ∈ S, mass j i) ≤ 1 := by
    induction d with
    | zero =>
        intro j hj S hS hprefix
        have hjn : j = n := by omega
        have hc : S.card ≤ 1 := Finset.card_le_one_iff.mpr (by
          intro i l hi hl
          exact hwordUnique i l (hS i hi) (hS l hl) (by simpa [hjn] using hprefix i hi l hl))
        have hc' : (S.card : ℝ) ≤ 1 := by exact_mod_cast hc
        simpa only [hjn, mass, Finset.Ico_self, Finset.prod_empty, Finset.sum_const,
          nsmul_eq_mul, mul_one] using hc'
    | succ d ih =>
        intro j hj S hS hprefix
        have hjn : j < n := by omega
        rcases S.eq_empty_or_nonempty with hS0 | ⟨p, hp⟩
        · simp [hS0]
        · let fiber (t : ℕ) := S.filter (fun i => a i j = t)
          have hf (t i : ℕ) (hi : i ∈ fiber t) : i ∈ S ∧ a i j = t :=
            Finset.mem_filter.mp hi
          have hmaps : ∀ i ∈ S, a i j ∈ Finset.Icc 1 H :=
            fun i hi => hexp i (hS i hi) j hjn
          calc
            (∑ i ∈ S, mass j i) =
                ∑ t ∈ Finset.Icc 1 H, ∑ i ∈ fiber t, mass j i :=
              (Finset.sum_fiberwise_of_maps_to hmaps (mass j)).symm
            _ ≤ ∑ t ∈ Finset.Icc 1 H, w p j t := by
              apply Finset.sum_le_sum
              intro t ht
              have hchild : (∑ i ∈ fiber t, mass (j + 1) i) ≤ 1 := by
                refine ih (j + 1) (by omega) (fiber t) (fun i hi => hS i (hf t i hi).1) ?_
                intro i hi l hl r hr
                by_cases hrj : r < j
                · exact hprefix i (hf t i hi).1 l (hf t l hl).1 r hrj
                · have hre : r = j := by omega
                  subst r
                  exact (hf t i hi).2.trans (hf t l hl).2.symm
              calc
                (∑ i ∈ fiber t, mass j i) =
                    w p j t * ∑ i ∈ fiber t, mass (j + 1) i := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro i hi
                  have hiS := (hf t i hi).1
                  have hsplit : mass j i = w i j (a i j) * mass (j + 1) i :=
                    Finset.prod_eq_prod_Ico_succ_bot hjn (fun k => w i k (a i k))
                  rw [hsplit, (hf t i hi).2, hbranch i (hS i hiS) p (hS p hp)
                    j hjn (hprefix i hiS p hp) t ht]
                _ ≤ w p j t * 1 :=
                  mul_le_mul_of_nonneg_left hchild ((hweights p (hS p hp) j hjn).2.1 t ht)
                _ = w p j t := mul_one _
            _ ≤ 1 := (hweights p (hS p hp) j hjn).2.2
  simpa only [mass, Nat.Ico_zero_eq_range] using
    (hmass n 0 (Nat.zero_add n) (Finset.range s)
      (fun _ hi => Finset.mem_range.mp hi) (fun _ _ _ _ r hr => by omega))


private theorem hit128 {u v w z : ℕ} (h : Odd z) (p : 4*v = 3*u+1)
    (q : 4*w = 3*v+1) (r : 4*z = 3*w+1) : u % 128 = 1 := by
  obtain ⟨t, ht⟩ := h
  have e : 27*u = 128*t + 27 := by omega
  have f : u + 128*(4*u) = 128*(19*t+4) + 1 := by omega
  have g := congrArg (fun y => y % 128) f
  simpa [Nat.add_mod] using g

private noncomputable def lg (x : ℝ) := Real.log x / Real.log 2
private lemma lm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x*y) = lg x + lg y := by
  unfold lg
  rw [Real.log_mul hx.ne' hy.ne', add_div]
private lemma lgPow (x : ℝ) (n : ℕ) : lg (x^n) = n * lg x := by
  unfold lg
  rw [Real.log_pow, mul_div_assoc]
private lemma lo {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_pos (by norm_num : (1:ℝ)<2)).le
private lemma l2 : lg 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
private lemma l1 : lg 1 = 0 := by simp [lg]
private lemma l3 : 19/12 ≤ lg 3 := by
  have g := lo (x := (2:ℝ)^19) (y := 3^12) (by norm_num) (by norm_num)
  rw [lgPow, lgPow, l2] at g
  norm_num at g
  linarith
private lemma lD : lg (26/5) ≤ 119/50 := by
  have g := lo (x := (26/5:ℝ)^50) (y := 2^119) (by positivity) (by norm_num)
  rw [lgPow, lgPow, l2] at g
  norm_num at g
  linarith

private def st (a : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if 0 < j ∧ a (i+j-1) = 2 then
    if 1 < j ∧ a (i+j-2) = 2 then 2 else 1
  else 0
private noncomputable def V (s : ℕ) : ℝ := if s = 0 then 1 else if s = 1 then 524/1000 else 2145/10000
private noncomputable def W (k : ℝ) (s t : ℕ) : ℝ :=
  (if t = 1 then 1 else if t = 2 then
    (if s = 0 then 8 * V 1 else if s = 1 then 8 * V 2 else V 2 / 2)
   else (1/1024:ℝ)^(t-2) + 8/k^2) / ((26/5) * V s)
private lemma vp (s : ℕ) : 1/8 ≤ V s ∧ V s ≤ 1 := by
  unfold V
  split_ifs <;> norm_num
private lemma wp {k : ℝ} (hk : 100 ≤ k) (s t : ℕ) : 0 < W k s t := by
  have hv : 0 < V s := by linarith [(vp s).1]
  have h1 : 0 < V 1 := by norm_num [V]
  have h2 : 0 < V 2 := by norm_num [V]
  unfold W
  split_ifs <;> positivity

private lemma budget (K s : ℕ) (hk : 2400 ≤ (K:ℝ)) :
    ∑ t ∈ Finset.Icc 1 (K), W K s t ≤ 1 := by
  let b : ℝ := if s = 0 then 8 * V 1 else if s = 1 then 8 * V 2 else V 2 / 2
  have hb : 1 + b + 1/200 ≤ 26/5 * V s := by
    unfold b V
    split_ifs <;> norm_num at *
  have hv : 0 < V s := by linarith [(vp s).1]
  have hK : 100 ≤ K := by exact_mod_cast (show (100:ℝ) ≤ K by linarith)
  have hN : 2 ≤ K := by omega
  let f (t : ℕ) : ℝ := if t = 1 then 1 else if t = 2 then b else (1/1024:ℝ)^(t-2) + 8/(K:ℝ)^2
  change (∑ t ∈ Finset.Icc 1 (K), f t / (26/5 * V s)) ≤ 1
  rw [← Finset.sum_div, div_le_iff₀ (by positivity), one_mul]
  have aux (m : ℕ) : (∑ t ∈ Finset.Icc 1 (m+2), f t) ≤
      1 + b + (1 - (1/1024:ℝ)^m)/1023 + m * (8/(K:ℝ)^2) := by
    induction m with
    | zero =>
      have e : Finset.Icc 1 (0+2:ℕ) = {1,2} := by ext t; simp; omega
      rw [e]
      norm_num [f]
    | succ m ih =>
      rw [show m.succ+2 = (m+2)+1 by omega, Finset.sum_Icc_succ_top (by omega)]
      have e : f (m+2+1) = (1/1024:ℝ)^(m+1) + 8/(K:ℝ)^2 := by
        simp only [f, if_neg (show m+2+1 ≠ 1 by omega), if_neg (show m+2+1 ≠ 2 by omega), show m+2+1-2=m+1 by omega]
      rw [e, Nat.cast_succ, pow_succ]
      linarith
  have ha := aux (K-2)
  rw [Nat.sub_add_cancel hN] at ha
  have hm : ((K-2:ℕ):ℝ) ≤ (K:ℝ) := by exact_mod_cast Nat.sub_le (K) 2
  have hc : ((K-2:ℕ):ℝ) * (8/(K:ℝ)^2) ≤ 1/300 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hk' : 2400 ≤ (K:ℝ) := hk
    nlinarith [mul_le_mul_of_nonneg_right hk' (show (0:ℝ) ≤ K by linarith)]
  linarith [show 0 ≤ (1/1024:ℝ)^(K-2) by positivity]

private lemma ld {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : lg (x/y) = lg x - lg y := by
  unfold lg
  rw [Real.log_div hx.ne' hy.ne', sub_div]

private lemma edge (k : ℝ) (hk : 2400 ≤ k) (s t : ℕ) (hs : s ≤ 2) (ht : 1 ≤ t)
    (htk : (t:ℝ) ≤ 2 * lg k + 2) :
    3*((t:ℝ)-1) - 119/50 - 4 * min (4 * ((t-2:ℕ):ℝ)) (2*lg k)
      - (if s = 2 ∧ t = 2 then 4 else 0) + lg (V (if t = 2 then min (s+1) 2 else 0)) - lg (V s)
      ≤ lg (W k s t) := by
  have hv (j : ℕ) : 0 < V j := by linarith [(vp j).1]
  have hk0 : 0 ≤ lg k := by linarith [lo (x:=1) (by norm_num) (show 1 ≤ k by linarith), l1]
  have h8 : lg 8 = 3 := by rw [show (8:ℝ) = 2^3 by norm_num, lgPow,l2]; norm_num
  have hv1 := hv 1
  have hv2 := hv 2
  unfold W
  rw [ld (by split_ifs <;> positivity)
    (mul_pos (by norm_num) (hv _)), lm (by norm_num) (hv _)]
  by_cases h : t = 1
  · subst t
    norm_num [V, l1, min_eq_left hk0, min_eq_left (show 0 ≤ 2*lg k by linarith)]
    linarith [lD]
  by_cases h' : t = 2
  · subst t
    interval_cases s <;> norm_num [min_eq_left (show 0 ≤ 2*lg k by linarith)]
    · rw [lm (by norm_num) (hv _), h8]
      linarith [lD]
    · rw [lm (by norm_num) (hv _), h8]
      linarith [lD]
    · rw [ld (hv _) (by norm_num), l2]
      linarith [lD]
  simp only [if_neg h, if_neg h', h', and_false, if_false]
  have v0 : lg (V 0) = 0 := by norm_num [V,l1]
  rw [v0]
  have ht2 : ((t-2:ℕ):ℝ) = (t:ℝ)-2 := Nat.cast_sub (by omega : 2 ≤ t) |>.trans (by norm_num)
  have ht3 : (3:ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
  rcases le_total (4 * ((t-2:ℕ):ℝ)) (2*lg k) with ha|ha
  · rw [min_eq_left ha]
    have g := lo (x:=(1/1024:ℝ)^(t-2)) (by positivity) (le_add_of_nonneg_right (show 0 ≤ 8/k^2 by positivity))
    have e : lg (1/1024) = -10 := by
      rw [show (1024:ℝ) = 2^10 by norm_num, ld (by norm_num) (by positivity), lgPow, l1,l2]
      norm_num
    rw [lgPow,e,ht2] at g
    linarith [lD]
  · rw [min_eq_right ha]
    have g := lo (x:=8/k^2) (by positivity) (le_add_of_nonneg_left (show 0 ≤ (1/1024:ℝ)^(t-2) by positivity))
    rw [ld (by norm_num) (by positivity),h8,lgPow] at g
    norm_num only [Nat.cast_ofNat] at g
    have hk1 := lo (x:=2^4) (by norm_num) (show (2:ℝ)^4 ≤ k by linarith)
    rw [lgPow,l2] at hk1
    norm_num at hk1
    linarith [lD]

private lemma grow (m : ℕ) (hm : 256 ≤ m) : 1000000*(m+1)^2 ≤ 3^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m h ih => rw [pow_succ 3 m]; nlinarith [Nat.mul_le_mul_right m h]

private lemma shiftSum (f : ℕ → ℝ) (s j : ℕ) :
    (∑ i ∈ Finset.range s, f (i+j)) + (∑ i ∈ Finset.range j, f i) =
      ∑ i ∈ Finset.range (j+s), f i := by
  rw [Finset.sum_range_add, add_comm]
  simp only [add_comm j]

private lemma upperSum (s : ℕ) (hs : 0 < s) (p : ℕ → ℝ) (hp : ∀ i, 0 < p i)
    (h : ∑ i ∈ Finset.range s, p i ≤ 1) :
    (∑ i ∈ Finset.range s, lg (p i)) ≤ -(s:ℝ)*lg s := by
  have hsp : (0:ℝ) < s := by positivity
  have h1 := Finset.sum_le_sum (s:=Finset.range s) (fun i _ => Real.log_le_sub_one_of_pos (mul_pos hsp (hp i)))
  simp only [Real.log_mul hsp.ne' (hp _).ne', Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, mul_one] at h1
  unfold lg
  rw [← Finset.sum_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  linarith [mul_le_mul_of_nonneg_left h hsp.le]

private lemma logProd (n : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 < f j) :
    lg (∏ j ∈ Finset.range n, f j) = ∑ j ∈ Finset.range n, lg (f j) := by
  induction n with
  | zero => simp [l1]
  | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, lm (Finset.prod_pos (fun i _ => hf i)) (hf n), ih]

private lemma stNext (a : ℕ → ℕ) (i j : ℕ) : st a i (j+1) =
    if a (i+j) = 2 then min (st a i j + 1) 2 else 0 := by
  unfold st
  rw [show i+(j+1)-1=i+j by omega, show i+(j+1)-2=i+j-1 by omega]
  split_ifs <;> omega

private lemma accum (K n s : ℕ) (hns : s+n = K) (hk : 0 ≤ lg K)
    (F C : ℕ → ℝ) (hf : ∀ i, 0 ≤ F i) (hf' : ∀ i, i < K → F i ≤ 2*lg K)
    (hc : ∀ i, 0 ≤ C i) :
    (∑ i ∈ Finset.range s, (F i - F (i+n))) ≥ -(n:ℝ)*(2*lg K) ∧
    (∑ i ∈ Finset.range s, ∑ j ∈ Finset.range n, C (i+j)) ≤ (n:ℝ) * ∑ i ∈ Finset.range (K-1), C i := by
  have mono (f : ℕ → ℝ) (h : ∀ i, 0 ≤ f i) {u v : ℕ} (hu : u ≤ v) :
      (∑ i ∈ Finset.range u, f i) ≤ ∑ i ∈ Finset.range v, f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hu) (fun i _ _ => h i)
  constructor
  · rw [Finset.sum_sub_distrib]
    have g := shiftSum F s n
    rw [add_comm n s, hns] at g
    have b := shiftSum F n s
    rw [hns] at b
    have e := Finset.sum_le_sum (s:=Finset.range n) (fun i hi => hf' (i+s) (by have := Finset.mem_range.mp hi; omega))
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at e
    linarith [Finset.sum_nonneg (s:=Finset.range n) (fun i _ => hf i)]
  · rw [Finset.sum_comm]
    have e (j : ℕ) (hj : j ∈ Finset.range n) : (∑ i ∈ Finset.range s, C (i+j)) ≤ ∑ i ∈ Finset.range (K-1), C i := by
      have := Finset.mem_range.mp hj
      linarith [shiftSum C s j, mono C hc (show j+s ≤ K-1 by omega), Finset.sum_nonneg (s:=Finset.range j) (fun i _ => hc i)]
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum e

theorem Conjectures.Collatz.ArcTripleTwoCost : (by
  classical
  exact (∀ (K : ℕ) (x a : ℕ → ℕ), 3^256 ≤ K →
      (∀ i : ℕ, i < K → Odd (x i) ∧ x i ≤ K^2) →
      (∀ i j : ℕ, i < j → j < K → x i ≠ x j) →
      (∀ i : ℕ, i+1 < K → 1 ≤ a i ∧ 2^(a i) * x (i+1) = 3*x i + 1) →
      let B := ((Finset.range (K-3)).filter (fun i => x i % 128 = 1)).card;
      3 / 100 * (K : ℝ) < (B : ℝ) +
        ∑ i ∈ Finset.range (K-1), min (4 * ((a i - 2 : ℕ) : ℝ)) (2 * Real.log K / Real.log 2))) := by
  classical
  intro K x a hK hx hd ha B
  let m := Nat.log 3 K
  have hk : 2400 ≤ K := by omega
  have kr : 2400 ≤ (K:ℝ) := by exact_mod_cast hk
  have hm : 256 ≤ m := Nat.le_log_of_pow_le (by norm_num) hK
  have low : 3^m ≤ K := Nat.pow_log_le_self 3 (by omega)
  have high : K < 3^(m+1) := Nat.lt_pow_succ_log_self (by norm_num) K
  let n := 2*(m+1)
  let s := K-n
  have big : 250000*n^2 ≤ K := by unfold n; nlinarith [grow m hm]
  have hn : 514 ≤ n := by unfold n; omega
  have nn : n ≤ n^2 := by exact Nat.le_self_pow (by norm_num) n
  have hns : s+n = K := by
    have : n ≤ K := by omega
    unfold s; omega
  have hs : 0 < s := by omega
  have kpos : (0:ℝ) < K := by positivity
  have kl : 0 ≤ lg K := by linarith [lo (x:=1) (by norm_num) (show 1 ≤ (K:ℝ) by linarith), l1]
  have ku : lg K ≤ n := by
    have e := lo kpos (show (K:ℝ) ≤ 3^(m+1) by exact_mod_cast high.le)
    rw [lgPow] at e
    have g := lo (x:=3) (by norm_num) (show (3:ℝ) ≤ 2^2 by norm_num)
    rw [lgPow,l2] at g
    unfold n
    norm_num at g
    push_cast at e ⊢
    linarith only [e, mul_le_mul_of_nonneg_left g (show 0 ≤ (m:ℝ)+1 by positivity)]
  have sl : 19/24*(n:ℝ)-3 ≤ lg s := by
    have hks : K ≤ 2*s := by omega
    have e := lo (x:=(3:ℝ)^m) (by positivity) (show (3:ℝ)^m ≤ 2*s by exact_mod_cast low.trans hks)
    rw [lgPow, lm (by norm_num) (by positivity),l2] at e
    unfold n
    push_cast
    linarith only [e,mul_le_mul_of_nonneg_left l3 (Nat.cast_nonneg (α:=ℝ) m)]
  have xp (i : ℕ) (hi : i < K) : 1 ≤ x i := by obtain ⟨t,ht⟩ := (hx i hi).1; omega
  have xr (i : ℕ) (hi : i < K) : (0:ℝ) < x i := by exact_mod_cast xp i hi
  let F (i : ℕ) := lg (x i)
  have f0 (i : ℕ) : 0 ≤ F i := by
    by_cases h : x i = 0
    · simp [F,h,lg]
    have e := lo (x:=1) (by norm_num) (show (1:ℝ) ≤ x i by exact_mod_cast (show 1 ≤ x i by omega))
    rwa [l1] at e
  have f1 (i : ℕ) (hi : i < K) : F i ≤ 2*lg K := by
    have e := lo (xr i hi) (show (x i:ℝ) ≤ (K:ℝ)^2 by exact_mod_cast (hx i hi).2)
    rw [lgPow] at e
    norm_num at e
    exact e
  have drift (i : ℕ) (hi : i+1 < K) :
      19/12 + F i - F (i+1) ≤ (a i:ℝ) ∧ (a i:ℝ) ≤ 2*lg K+2 := by
    have he : (2:ℝ)^a i * x (i+1) = 3*x i + 1 := by exact_mod_cast (ha i hi).2
    have g : lg (3*x i + 1) = (a i:ℝ) + F (i+1) := by
      rw [← he, lm (by positivity) (xr _ hi), lgPow,l2,mul_one]
    have xi := xr i (by omega)
    have e := lo (mul_pos (by norm_num : (0:ℝ)<3) xi) (show 3*(x i:ℝ) ≤ 3*x i+1 by linarith)
    rw [lm (by norm_num) xi,g] at e
    have xi' : (1:ℝ) ≤ x i := by exact_mod_cast xp i (by omega)
    have u := lo (x:=3*x i+1) (by positivity) (show 3*(x i:ℝ)+1 ≤ 2^2*(x i:ℝ) by linarith)
    rw [g,lm (by positivity) xi,lgPow,l2] at u
    norm_num at u
    change lg 3 + F i ≤ _ at e
    change _ ≤ 2 + F i at u
    constructor <;> linarith [l3,f0 (i+1), f1 i (by omega)]
  let w (i j : ℕ) := W K (st a i j)
  let p (i : ℕ) := ∏ j ∈ Finset.range n, w i j (a (i+j))
  have pos (i j t : ℕ) : 0 < w i j t := wp (by linarith) _ _
  have mass : ∑ i ∈ Finset.range s, p i ≤ 1 := by
    refine capWords s n K (fun i j => x (i+j)) (fun i j => a (i+j)) w ?_ ?_ ?_ ?_
    · intro i hi
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro j hj
        change x (i+j) % 2 = 1
        obtain ⟨t,ht⟩ := (hx (i+j) (by omega)).1
        omega
      · intro j hj
        dsimp only
        rw [← Nat.add_assoc]
        exact ha (i+j) (by omega)
      · have e := Nat.pow_le_pow_left high.le 2
        rw [← pow_mul, mul_comm (m+1) 2] at e
        change K^2 ≤ 3^n at e
        have pp : 0 < 3^n := by positivity
        exact lt_of_le_of_lt ((hx (i+n) (by omega)).2.trans e) (by omega)
    · intro i hi l hl he
      change i < s at hi
      change l < s at hl
      change x (i+n) = x (l+n) at he
      rcases lt_trichotomy i l with h|h|h
      · exact False.elim (hd _ _ (by exact Nat.add_lt_add_right h n) (by omega) he)
      · exact h
      · exact False.elim (hd _ _ (by exact Nat.add_lt_add_right h n) (by omega) he.symm)
    · intro i hi j hj
      refine ⟨?_,fun t _ => (pos i j t).le,budget K _ kr⟩
      have d := (drift (i+j) (by omega)).2
      have e : 2*n+2 ≤ K := by omega
      have er : 2*(n:ℝ)+2 ≤ K := by exact_mod_cast e
      exact_mod_cast (show (a (i+j):ℝ) ≤ K by linarith)
    · intro i hi l hl j hj hp t ht
      have eq : st a i j = st a l j := by
        unfold st
        by_cases h : 0 < j
        · rw [show i+j-1=i+(j-1) by omega, show l+j-1=l+(j-1) by omega, hp _ (by omega)]
          by_cases h' : 1 < j
          · rw [show i+j-2=i+(j-2) by omega, show l+j-2=l+(j-2) by omega, hp (j-2) (by omega)]
          · simp [h']
        · simp [h]
      unfold w
      rw [eq]
  let cost (r : ℕ) := min (4 * ((a r - 2 : ℕ) : ℝ)) (2 * lg K)
  let hit (r : ℕ) : ℝ := if 2 ≤ r ∧ x (r-2) % 128 = 1 then 1 else 0
  let C (r : ℕ) := cost r + hit r
  have c0 (r : ℕ) : 0 ≤ C r := by
    unfold C cost hit
    split_ifs <;> positivity
  have hits : ∑ r ∈ Finset.range (K-1), hit r = (B:ℝ) := by
    rw [show K-1=2+(K-3) by omega, Finset.sum_range_add]
    have e (i : ℕ) : hit (2+i) = if x i % 128 = 1 then 1 else 0 := by
      simp [hit,show 2 ≤ 2+i by omega]
    simp only [e]
    have g : ∑ r ∈ Finset.range 2, hit r = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hit, not_le.mpr (Finset.mem_range.mp hi)]
    rw [g, zero_add]
    unfold B
    simp [← Finset.sum_filter]
  have step (i j : ℕ) (hi : i < s) (hj : j < n) :
      -(63/100:ℝ) + 3*(F (i+j)-F (i+(j+1))) - 4*C (i+j) +
        (lg (V (st a i (j+1))) - lg (V (st a i j))) ≤ lg (w i j (a (i+j))) := by
    have d := drift (i+j) (by omega)
    have st2 : st a i j ≤ 2 := by unfold st; split_ifs <;> omega
    have e := edge K kr _ _ st2 (ha (i+j) (by omega)).1 d.2
    rw [← stNext] at e
    have b : (if st a i j = 2 ∧ a (i+j) = 2 then (4:ℝ) else 0) ≤ 4*hit (i+j) := by
      split
      · rename_i h
        have u := h.1
        unfold st at u
        have z : 1 < j ∧ a (i+j-2)=2 ∧ a (i+j-1)=2 := by split_ifs at u <;> omega
        have q := (ha (i+j-2) (by omega)).2
        have r := (ha (i+j-1) (by omega)).2
        have t := (ha (i+j) (by omega)).2
        rw [z.2.1,show i+j-2+1=i+j-1 by omega] at q
        rw [z.2.2,show i+j-1+1=i+j by omega] at r
        rw [h.2] at t
        have y := hit128 (hx (i+j+1) (by omega)).1 q r t
        simp [hit,y,show 2 ≤ i+j by omega]
      · unfold hit; split <;> norm_num
    rw [← Nat.add_assoc i j 1]
    unfold C cost w
    linarith [d.1]
  have win (i : ℕ) (hi : i ∈ Finset.range s) :
      -(63/100:ℝ)*n + 3*(F i-F (i+n)) - 4*(∑ j ∈ Finset.range n, C (i+j)) - 3 ≤ lg (p i) := by
    have e := Finset.sum_le_sum (s:=Finset.range n) (fun j hj => step i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj))
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at e
    have u := Finset.sum_range_sub (fun j => F (i+j)) n
    have v := Finset.sum_range_sub (fun j => lg (V (st a i j))) n
    rw [Finset.sum_sub_distrib] at u v
    have y := lo (by norm_num : (0:ℝ)<1/8) (vp (st a i n)).1
    rw [ld (by norm_num) (by norm_num),l1,show (8:ℝ)=2^3 by norm_num,lgPow,l2] at y
    have z := lo (by linarith [(vp (st a i 0)).1] : 0 < V (st a i 0)) (vp (st a i 0)).2
    rw [l1] at z
    unfold p
    rw [logProd n _ (fun j => pos i j _)]
    norm_num at y
    simp only [Nat.add_zero] at u
    linarith
  have ub := upperSum s hs p (fun i => Finset.prod_pos (fun j _ => pos i j _)) mass
  have lb := Finset.sum_le_sum win
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at lb
  have ac := accum K n s hns kl F C f0 f1 c0
  simp only [Finset.sum_sub_distrib] at ac
  by_contra! bad
  have cheap : (∑ i ∈ Finset.range (K-1), C i) ≤ 3/100*(K:ℝ) := by
    unfold C cost
    rw [Finset.sum_add_distrib,hits,add_comm]
    simpa only [lg,mul_div_assoc] using bad
  have nr : (514:ℝ) ≤ n := by exact_mod_cast hn
  have sr : (0:ℝ) < s := by positivity
  have br : 250000*(n:ℝ)^2 ≤ K := by exact_mod_cast big
  have eqr : (s:ℝ)+n = K := by exact_mod_cast hns
  have b1 := mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg (α:=ℝ) n)
  have b2 := mul_le_mul_of_nonneg_left sl sr.le
  have b3 := mul_le_mul_of_nonneg_left ku (Nat.cast_nonneg (α:=ℝ) n)
  have b4 := mul_le_mul_of_nonneg_right nr sr.le
  have nnr : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast nn
  have b5 : (1000:ℝ)*n^2 ≤ s := by linarith only [nnr,br,eqr,nr]
  linarith only [ub,lb,ac.1,ac.2,b1,b2,b3,b4,b5,sr,congrArg (fun y : ℝ => (n:ℝ)*y) eqr]
