import Mathlib

namespace WhFiveInternal
noncomputable section
open scoped Classical

private theorem totalZero (N : ℕ) (hN : 16 ≤ N) (z : ℕ → ℝ)
    (hz : ∀ q r : ℕ, 1 ≤ q → q^4 ≤ N → r < q →
      (∑ x ∈ (Finset.Icc 1 N).filter (fun x => x % q = r), z x) = 0) :
    (∑ x ∈ Finset.Icc 1 N, z x) = 0 := by
  have hh := hz 1 0 le_rfl (by simpa using (show 1 ≤ N by omega)) (by omega)
  have eq : (Finset.Icc 1 N).filter (fun x => x % 1 = 0) = Finset.Icc 1 N := by
    ext x
    simp only [Finset.mem_filter, Nat.mod_one, and_true]
  rw [eq] at hh
  exact hh

private theorem threshold (I : Finset ℕ) (a : ℕ → ℝ) (c L : ℝ)
    (h : (((I.filter (fun i => 2*L < a i)).card : ℝ) -
      ((I.filter (fun i => a i < -(5*L/2))).card : ℝ)) ≤ -c*L)
    (t : ℝ) (ht : 2*L ≤ t) (hu : t ≤ 5*L/2) :
    (((I.filter (fun i => t < a i)).card : ℝ) -
      ((I.filter (fun i => a i < -t)).card : ℝ)) ≤ -c*L := by
  refine le_trans (sub_le_sub ?_ ?_) h
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, ha⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, ht.trans_lt ha⟩
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi, ha⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi, ha.trans_le (neg_le_neg hu)⟩

private theorem window (F : ℕ → ℝ) (h x : ℕ) :
    (∑ r ∈ Finset.Ioc (x-h) x, (F r - F (r-1))) = F x - F (x-h) := by
  have aux (a b : ℕ) (hab : a ≤ b) :
      (∑ r ∈ Finset.Ioc a b, (F r - F (r-1))) = F b - F a := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hs : Finset.Ioc a (b+1) = insert (b+1) (Finset.Ioc a b) := by
        ext r
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      rw [hs, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      ring
  exact aux _ _ (Nat.sub_le _ _)

private theorem mirror (N h : ℕ) (F : ℕ → ℝ) (hf : F 0 = 0) :
    let B := fun d : ℕ => ∑ x ∈ Finset.Ico 1 N, F x * F (N-x-d)
    (∑ x ∈ Finset.Ico 1 N, (F x - F (x-h)) * (F (N-x) - F (N-x-h))) =
      B 0 - 2 * B h + B (2*h) := by
  have shift (d : ℕ) : (∑ x ∈ Finset.Ico 1 N, F (x-h) * F (N-x-d)) =
      ∑ y ∈ Finset.Ico 1 N, F y * F (N-y-(h+d)) := by
    let S := Finset.Ico 1 N
    have left : (∑ x ∈ S, F (x-h) * F (N-x-d)) =
        ∑ x ∈ S.filter (fun x => h < x), F (x-h) * F (N-x-d) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hn
      have hx' : x ≤ h := le_of_not_gt (fun hh => hn (Finset.mem_filter.mpr ⟨hx, hh⟩))
      rw [Nat.sub_eq_zero_of_le hx', hf, zero_mul]
    have right : (∑ y ∈ S, F y * F (N-y-(h+d))) =
        ∑ y ∈ S.filter (fun y => y+h < N), F y * F (N-y-(h+d)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro y hy hn
      have hy' : N ≤ y+h := le_of_not_gt (fun hh => hn (Finset.mem_filter.mpr ⟨hy, hh⟩))
      rw [show N-y-(h+d) = 0 by omega, hf, mul_zero]
    rw [left, right]
    refine Finset.sum_bij (fun x _ => x-h) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx ⊢
      omega
    · intro x hx y hy he
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx hy
      omega
    · intro y hy
      refine ⟨y+h, ?_, Nat.add_sub_cancel y h⟩
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hy ⊢
      omega
    · intro x hx
      have hh := (Finset.mem_filter.mp hx).2
      rw [show N-x-d = N-(x-h)-(h+d) by omega]
  have s0 := shift 0
  simp only [Nat.sub_zero, Nat.add_zero] at s0
  have sh := shift h
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, s0, sh, two_mul, Nat.sub_zero]
  ring

private theorem residueAverage (q : ℕ) (hq : 1 ≤ q) (n r : ℕ) (hr : r < q) :
    (∑ j ∈ Finset.range q, if (n+j) % q = r then (1:ℝ) else 0) = 1 := by
  let k := (r + q - n % q) % q
  have hn := Nat.mod_lt n hq
  have hk : k < q := Nat.mod_lt _ hq
  have eqk : (n+k) % q = r := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hk]
    unfold k
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (show n % q ≤ r+q by omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr hk)]
  · simp [eqk]
  · intro j hj hjk
    apply if_neg
    intro he
    have hj' := Finset.mem_range.mp hj
    have hm : (n+j) % q = (n+k) % q := he.trans eqk.symm
    rw [Nat.add_mod, Nat.mod_eq_of_lt hj', Nat.add_mod n k, Nat.mod_eq_of_lt hk] at hm
    have small (u : ℕ) (hu : u < q) : (n % q+u) % q = if n % q+u < q then n % q+u else n % q+u-q := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega : q ≤ n % q+u), Nat.mod_eq_of_lt (by omega)]
    rw [small j hj', small k hk] at hm
    split_ifs at hm <;> omega

private theorem cancel (q : ℕ) (hq : 1 ≤ q) (r : ℕ) (hr : r < q)
    (S : Finset ℕ) (z : ℕ → ℝ) (hz : ∑ n ∈ S, z n = 0) :
    (∑ j ∈ Finset.range q, ∑ n ∈ S, if (n+j) % q = r then z n else 0) = 0 := by
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro n _
  have he := congrArg (fun u : ℝ => u * z n) (residueAverage q hq n r hr)
  simpa only [Finset.sum_mul, ite_mul, one_mul, zero_mul] using he

private theorem imbalance (I J : Finset ℕ) (a : ℕ → ℝ) (c L : ℝ)
    (hL : 0 < L) (hJI : J ⊆ I) (hj : c*L ≤ J.card)
    (hs : ∀ i ∈ J, a i < -(5*L/2))
    (hp : ∀ i ∈ I, 2*L < a i → 0 < i ∧ i-1 ∈ I ∧ i-1 ∉ J ∧ a (i-1) < -(5*L/2))
    (t : ℝ) (ht : 2*L ≤ t) (hu : t ≤ 5*L/2) :
    (((I.filter (fun i => t < a i)).card : ℝ) -
      ((I.filter (fun i => a i < -t)).card : ℝ)) ≤ -c*L := by
  refine threshold I a c L ?_ t ht hu
  let P := I.filter (fun i => 2*L < a i)
  let Q := I.filter (fun i => a i < -(5*L/2))
  have prev (i : ℕ) (hi : i ∈ P) : 0 < i ∧ i-1 ∈ Q \ J := by
    obtain ⟨hi, ha⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi0, hiI, hn, hneg⟩ := hp i hi ha
    exact ⟨hi0, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hiI, hneg⟩, hn⟩⟩
  have hc : P.card ≤ (Q \ J).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => i-1)
    · intro i hi
      exact (prev i hi).2
    · intro i hi j hj he
      have hi0 := (prev i hi).1
      have hj0 := (prev j hj).1
      change i-1 = j-1 at he
      omega
  have hjq : J ⊆ Q := fun i hi => Finset.mem_filter.mpr ⟨hJI hi, hs i hi⟩
  have hsum : P.card + J.card ≤ Q.card := by
    rw [Finset.card_sdiff_of_subset hjq] at hc
    have hle := Finset.card_le_card hjq
    omega
  have hreal : (P.card : ℝ) + J.card ≤ Q.card := by exact_mod_cast hsum
  change (P.card : ℝ) - Q.card ≤ -c*L
  linarith

private theorem profile (N : ℕ) (hN : 16 ≤ N) (F : ℕ → ℝ) (hf : F 0 = 0)
    (I J : Finset ℕ) (c L : ℝ) (hL : 0 < L) (hJI : J ⊆ I) (hj : c*L ≤ J.card) :
    let B := fun d : ℕ => ∑ x ∈ Finset.Ico 1 N, F x * F (N-x-d)
    let U := fun i : ℕ => (B 0 - B (2^i)) / ((2:ℝ)^i*N)
    (∀ i ∈ J, U i + 2*L ≤ U (i+1)) →
    (∀ i ∈ I, U (i+1) + L < U i →
      0 < i ∧ i-1 ∈ I ∧ i-1 ∉ J ∧ U (i-1) + 2*L ≤ U i) →
    let D := fun h x : ℕ => ∑ r ∈ Finset.Ioc (x-h) x, (F r - F (r-1))
    let a := fun i : ℕ => (∑ x ∈ Finset.Ico 1 N, D (2^i) x * D (2^i) (N-x)) / ((2:ℝ)^i*N)
    ∀ t : ℝ, 2*L ≤ t → t ≤ 5*L/2 →
      (((I.filter (fun i => t < a i)).card : ℝ) -
        ((I.filter (fun i => a i < -t)).card : ℝ)) ≤ -c*L := by
  intro B U hs hp D a
  have ha (i : ℕ) : a i = 2 * (U i - U (i+1)) := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hm := mirror N (2^i) F hf
    change (∑ x ∈ Finset.Ico 1 N, (F x - F (x-2^i)) * (F (N-x) - F (N-x-2^i))) =
      B 0 - 2 * B (2^i) + B (2*2^i) at hm
    unfold a D
    simp only [window, hm]
    unfold U
    rw [pow_succ (2:ℕ), Nat.mul_comm (2^i) 2, pow_succ (2:ℝ)]
    field_simp
    ring
  refine imbalance I J a c L hL hJI hj ?_ ?_
  · intro i hi
    rw [ha]
    linarith [hs i hi]
  · intro i hi hai
    rw [ha] at hai
    obtain ⟨hi0, him, hn, hd⟩ := hp i hi (by linarith)
    refine ⟨hi0, him, hn, ?_⟩
    rw [ha, Nat.sub_add_cancel hi0]
    linarith

private theorem paired (I J : Finset ℕ) (U : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (sep : ∀ j ∈ J, j+1 ∈ I ∧ j+1 ∉ J ∧ j+2 ∉ J)
    (low : ∀ j ∈ J, U j = 0)
    (mid : ∀ j ∈ J, 2*L ≤ U (j+1))
    (high : ∀ j ∈ J, U (j+1) + 2*L ≤ U (j+2))
    (support : ∀ i, |U i| ≤ L/4 ∨ ∃ j ∈ J, i = j+1 ∨ i = j+2) :
    (∀ i ∈ J, U i + 2*L ≤ U (i+1)) ∧
    (∀ i ∈ I, U (i+1) + L < U i →
      0 < i ∧ i-1 ∈ I ∧ i-1 ∉ J ∧ U (i-1) + 2*L ≤ U i) := by
  have lower (i : ℕ) : -(L/4) ≤ U i := by
    rcases support i with he | ⟨j, hj, he | he⟩
    · exact (abs_le.mp he).1
    · rw [he]
      linarith [mid j hj]
    · rw [he]
      linarith [mid j hj, high j hj]
  constructor
  · intro i hi
    rw [low i hi, zero_add]
    exact mid i hi
  · intro i _ hi
    rcases support i with he | ⟨j, hj, he | he⟩
    · linarith [lower (i+1), (abs_le.mp he).2]
    · subst i
      change U (j+2) + L < U (j+1) at hi
      linarith [high j hj]
    · subst i
      exact ⟨by omega, (sep j hj).1, (sep j hj).2.1, high j hj⟩

private theorem expBound (k : ℕ) (hk : 1 ≤ k) : 100*k ≤ 2^(8*k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.mul_add 8, pow_add]
    norm_num
    omega

private theorem scales (k : ℕ) (hk : 1 ≤ k) :
    let N : ℕ := 2^(100*k)
    let L := Real.log N
    let I := (Finset.range N).filter fun i => 4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
    let J := (Finset.range k).image (fun j => 72*k+4*j)
    J ⊆ I ∧ (1/100:ℝ)*L ≤ J.card ∧
    (∀ j ∈ J, j+1 ∈ I ∧ j+1 ∉ J ∧ j+2 ∉ J) := by
  intro N L I J
  have hn : (N:ℝ) = 2^(100*k) := by simp [N]
  have hL : L ≤ 100*(k:ℝ) := by
    unfold L
    rw [hn, Real.log_pow]
    push_cast
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_of_le_one_right (by positivity) hl
  have hx : 100*(k:ℝ) ≤ (2:ℝ)^(8*k) := by exact_mod_cast expBound k hk
  have hI (i : ℕ) (hi : 72*k ≤ i) (hu : i ≤ 76*k) : i ∈ I := by
    have hpow : 4*2^i ≤ N := by
      change 2^2 * 2^i ≤ (2:ℕ)^(100*k)
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : i < 2^i := Nat.lt_two_pow_self
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpow, ?_, ?_⟩
    · exact (hL.trans hx).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    · have hl0 : 0 ≤ L := Real.log_nonneg (by rw [hn]; exact one_le_pow₀ (by norm_num))
      have hs := pow_le_pow_left₀ hl0 (hL.trans hx) 2
      refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)^i)).trans ?_
      rw [← pow_mul, ← pow_add, hn]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hc : J.card = k := by
    unfold J
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j he
    change 72*k+4*i = 72*k+4*j at he
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hj' := Finset.mem_range.mp hj
    exact hI _ (by omega) (by omega)
  · rw [hc]
    linarith
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have hj' := Finset.mem_range.mp hj
    refine ⟨hI _ (by omega) (by omega), ?_, ?_⟩
    · intro ha
      obtain ⟨a, _, he⟩ := Finset.mem_image.mp ha
      omega
    · intro ha
      obtain ⟨a, _, he⟩ := Finset.mem_image.mp ha
      omega

private theorem tail (F : ℕ → ℝ) (N d : ℕ) (A L : ℝ) (hn : 0 < N) (hd : 0 < d)
    (hb : ∀ n, |F n| ≤ A) (ha : A^2 ≤ (d:ℝ)*(L/4)) :
    |(∑ x ∈ Finset.Ico 1 N, F x * F (N-x-d)) / ((d:ℝ)*N)| ≤ L/4 := by
  rw [abs_div, abs_of_pos (by positivity : 0 < (d:ℝ)*N)]
  apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)*N)).mpr
  calc
    _ ≤ ∑ x ∈ Finset.Ico 1 N, |F x * F (N-x-d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Finset.Ico 1 N, A^2 := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, sq]
      exact mul_le_mul (hb x) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb x))
    _ = ((Finset.Ico 1 N).card:ℝ)*A^2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N:ℝ)*A^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg A)
      exact Nat.cast_le.mpr (by rw [Nat.card_Ico]; omega)
    _ ≤ (N:ℝ)*((d:ℝ)*(L/4)) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = L/4 * ((d:ℝ)*N) := by ring

private theorem resonance (H d : ℕ) (b : ℤ) (l l' : ℕ) (hH : 0 < H)
    (hb : b = 2 ∨ b = 4)
    (hd : d < H ∨ d = H ∨ d = 2*H ∨ d = 4*H ∨ ∃ m : ℕ, d = 8*m*H)
    (he : |(d:ℤ) - (8*((l':ℤ)-l)+b)*H| < (H:ℤ)) :
    l = l' ∧ (d:ℤ) = b*H := by
  have gap (u v : ℤ) (hu : |u*H-v*H| < (H:ℤ)) : u = v := by
    rw [← sub_mul, abs_mul, abs_of_pos (by omega : 0 < (H:ℤ))] at hu
    have hlt : |u-v| < 1 := by
      apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ (H:ℤ))
      simpa using hu
    rw [abs_lt] at hlt
    omega
  rcases hd with hd | hd | hd | hd | ⟨m, hd⟩
  · rw [abs_lt] at he
    rcases le_or_gt l l' with h | h
    · have hu : (2:ℤ)*H ≤ (8*((l':ℤ)-l)+b)*H := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have hu : (8*((l':ℤ)-l)+b)*H ≤ (-4:ℤ)*H := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  · subst d
    have := gap 1 (8*((l':ℤ)-l)+b) (by simpa using he)
    omega
  · subst d
    push_cast at he ⊢
    have := gap 2 (8*((l':ℤ)-l)+b) he
    rw [show b = 2 by omega]
    exact ⟨by omega, rfl⟩
  · subst d
    push_cast at he ⊢
    have := gap 4 (8*((l':ℤ)-l)+b) he
    rw [show b = 4 by omega]
    exact ⟨by omega, rfl⟩
  · subst d
    push_cast at he
    have := gap (8*m) (8*((l':ℤ)-l)+b) he
    omega

private theorem shifts (Q : ℕ) : ∃ (S : Finset ℕ) (p : ℕ → ℝ),
    (∀ s ∈ S, s ≤ Q^2 ∧ 0 ≤ p s) ∧ (∑ s ∈ S, p s) = 1 ∧
    ∀ q r n : ℕ, 1 ≤ q → q ≤ Q → r < q →
      (∑ s ∈ S, p s * (if (n+s) % q = r then (1:ℝ) else 0)) = 1/(q:ℝ) := by
  induction Q with
  | zero =>
    refine ⟨{0}, fun _ => 1, ?_, by simp, ?_⟩
    · simp
    · intro q r n hq hq' _
      omega
  | succ Q ih =>
    obtain ⟨S, p, hs, hsum, hu⟩ := ih
    let R := Finset.range (Q+1)
    let V := Finset.range ((Q+1)^2+1)
    let w := fun t : ℕ => (∑ s ∈ S, p s * ∑ j ∈ R, if s+j = t then (1:ℝ) else 0) / ((Q+1:ℕ):ℝ)
    have hpos : (0:ℝ) < ((Q+1:ℕ):ℝ) := by positivity
    have conv (f : ℕ → ℝ) : (∑ t ∈ V, w t * f t) =
        (∑ s ∈ S, p s * ∑ j ∈ R, f (s+j)) / ((Q+1:ℕ):ℝ) := by
      simp only [w, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro s hS
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hm : s+j ∈ V := by
        have h1 := (hs s hS).1
        have h2 := Finset.mem_range.mp hj
        apply Finset.mem_range.mpr
        nlinarith
      simp [ite_mul, hm]
    refine ⟨V, w, ?_, ?_, ?_⟩
    · intro t ht
      refine ⟨Nat.le_of_lt_succ (Finset.mem_range.mp ht), ?_⟩
      apply div_nonneg _ hpos.le
      apply Finset.sum_nonneg
      intro s hS
      apply mul_nonneg (hs s hS).2
      apply Finset.sum_nonneg
      intro j _
      split <;> norm_num
    · have hc := conv (fun _ => 1)
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hsum, one_mul] at hc
      rw [hc]
      simp only [R, Finset.card_range]
      exact div_self hpos.ne'
    · intro q r n hq hq' hr
      rw [conv (fun t => if (n+t) % q = r then (1:ℝ) else 0)]
      rcases eq_or_lt_of_le hq' with he | he
      · subst q
        have heq (s : ℕ) : (∑ j ∈ R, if (n+(s+j)) % (Q+1) = r then (1:ℝ) else 0) = 1 := by
          simp only [← Nat.add_assoc]
          exact residueAverage (Q+1) hq (n+s) r hr
        simp only [heq, mul_one, hsum]
      · simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        have heq (j : ℕ) : (∑ s ∈ S, p s * (if (n+(s+j)) % q = r then (1:ℝ) else 0)) = 1/(q:ℝ) := by
          simpa only [show ∀ s : ℕ, n+(s+j) = n+j+s by intro s; omega] using hu q r (n+j) hq (by omega) hr
        simp only [heq, Finset.sum_const, nsmul_eq_mul, R, Finset.card_range]
        exact mul_div_cancel_left₀ _ hpos.ne'

private theorem translateCancel (N Q : ℕ) (S : Finset ℕ) (p g : ℕ → ℝ)
    (hs : ∀ s ∈ S, s ≤ Q^2 ∧ 0 ≤ p s)
    (hu : ∀ q r n : ℕ, 1 ≤ q → q ≤ Q → r < q →
      (∑ s ∈ S, p s * (if (n+s) % q = r then (1:ℝ) else 0)) = 1/(q:ℝ))
    (hg : ∀ n, n = 0 ∨ N < n+Q^2 → g n = 0)
    (hz : (∑ n ∈ Finset.Icc 1 N, g n) = 0)
    (q r : ℕ) (hq : 1 ≤ q) (hq' : q ≤ Q) (hr : r < q) :
    (∑ x ∈ (Finset.Icc 1 N).filter (fun x => x % q=r), ∑ s ∈ S, p s * g (x-s)) = 0 := by
  let T := Finset.Icc 1 N
  let f := fun x : ℕ => if x % q = r then (1:ℝ) else 0
  have reindex (s : ℕ) (hS : s ∈ S) :
      (∑ x ∈ T.filter (fun x => x % q=r), g (x-s)) = ∑ n ∈ T, f (n+s) * g n := by
    have h1 : (∑ x ∈ T.filter (fun x => x % q=r), g (x-s)) =
        ∑ x ∈ T.filter (fun x => s < x), f x * g (x-s) := by
      rw [Finset.sum_filter]
      have e : (∑ x ∈ T, if x % q=r then g (x-s) else 0) = ∑ x ∈ T, f x * g (x-s) := by
        simp [f, ite_mul]
      rw [e]
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hn
      have hxs : x ≤ s := le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩))
      rw [hg _ (Or.inl (Nat.sub_eq_zero_of_le hxs)), mul_zero]
    have h2 : (∑ n ∈ T, f (n+s) * g n) = ∑ n ∈ T.filter (fun n => n+s ≤ N), f (n+s) * g n := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro n hn hne
      have hn' : N < n+s := lt_of_not_ge (fun h => hne (Finset.mem_filter.mpr ⟨hn,h⟩))
      have hs' := (hs s hS).1
      rw [hg _ (Or.inr (by omega)), mul_zero]
    rw [h1, h2]
    symm
    refine Finset.sum_bij (fun n _ => n+s) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [T, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      omega
    · intro n _ m _ he
      omega
    · intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_Icc] at hx
      refine ⟨x-s, ?_, by omega⟩
      simp only [T, Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro n _
      rw [Nat.add_sub_cancel]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s ∈ S, ∑ n ∈ T, p s * f (n+s) * g n := by
      refine Finset.sum_congr rfl ?_
      intro s hS
      rw [← Finset.mul_sum, reindex s hS, Finset.mul_sum]
      simp only [mul_assoc]
    _ = ∑ n ∈ T, (1/(q:ℝ)) * g n := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro n _
      rw [← Finset.sum_mul, ← hu q r n hq hq' hr]
    _ = 0 := by rw [← Finset.mul_sum, hz, mul_zero]

private theorem avgAbs (S : Finset ℕ) (p f : ℕ → ℝ) (A : ℝ)
    (hp : ∀ s ∈ S, 0 ≤ p s) (hp1 : ∑ s ∈ S, p s = 1)
    (hf : ∀ s ∈ S, |f s| ≤ A) : |∑ s ∈ S, p s * f s| ≤ A := by
  calc
    _ ≤ ∑ s ∈ S, |p s * f s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ S, p s * A := by
      apply Finset.sum_le_sum
      intro s hs
      rw [abs_mul, abs_of_nonneg (hp s hs)]
      exact mul_le_mul_of_nonneg_left (hf s hs) (hp s hs)
    _ = A := by rw [← Finset.sum_mul, hp1, one_mul]

private theorem avgSq (S : Finset ℕ) (p f : ℕ → ℝ)
    (hp : ∀ s ∈ S, 0 ≤ p s) (hp1 : ∑ s ∈ S, p s = 1) :
    (∑ s ∈ S, p s * f s)^2 ≤ ∑ s ∈ S, p s * (f s)^2 := by
  let a := ∑ s ∈ S, p s * f s
  have h : (∑ s ∈ S, (2*a*(p s*f s) - p s*a^2)) ≤ ∑ s ∈ S, p s * (f s)^2 := by
    apply Finset.sum_le_sum
    intro s hs
    nlinarith only [mul_nonneg (hp s hs) (sq_nonneg (f s-a))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp1] at h
  change 2*a*a - 1*a^2 ≤ _ at h
  change a^2 ≤ _
  linarith only [h]

private theorem smooth (N Q : ℕ) (S : Finset ℕ) (p G : ℕ → ℝ)
    (hs : ∀ s ∈ S, s ≤ Q^2 ∧ 0 ≤ p s) (hp1 : ∑ s ∈ S, p s = 1)
    (hu : ∀ q r n : ℕ, 1 ≤ q → q ≤ Q → r < q →
      (∑ s ∈ S, p s * (if (n+s) % q = r then (1:ℝ) else 0)) = 1/(q:ℝ))
    (hG : ∀ n, n = 0 ∨ N ≤ n+Q^2 → G n = 0)
    (hg : ∀ n, |G n - G (n-1)| ≤ 1) :
    let F := fun x => ∑ s ∈ S, p s * G (x-s)
    let z := fun x => F x - F (x-1)
    F 0 = 0 ∧ (∀ n, |z n| ≤ 1 ∧ (n = 0 ∨ N < n → z n = 0)) ∧
    (∀ q r : ℕ, 1 ≤ q → q ≤ Q → r < q →
      (∑ x ∈ (Finset.Icc 1 N).filter (fun x => x % q=r), z x) = 0) := by
  intro F z
  let g := fun n => G n - G (n-1)
  have hg0 (n : ℕ) (hn : n = 0 ∨ N < n+Q^2) : g n = 0 := by
    unfold g
    rw [hG n (by omega), hG (n-1) (by omega), sub_zero]
  have hsum : (∑ n ∈ Finset.Icc 1 N, g n) = 0 := by
    have he : Finset.Icc 1 N = Finset.Ioc (N-N) N := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega
    unfold g
    rw [he, window G N N, hG N (by omega), hG (N-N) (by omega), sub_zero]
  have hz (x : ℕ) : z x = ∑ s ∈ S, p s * g (x-s) := by
    unfold z F g
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [mul_sub, show x-1-s = x-s-1 by omega]
  refine ⟨?_, ?_, ?_⟩
  · unfold F
    exact Finset.sum_eq_zero (fun s _ => by rw [hG (0-s) (by omega), mul_zero])
  · intro n
    rw [hz]
    constructor
    · exact avgAbs S p (fun s => g (n-s)) 1 (fun s h => (hs s h).2) hp1 (fun s _ => hg _)
    · intro hn
      apply Finset.sum_eq_zero
      intro s h
      have hle := (hs s h).1
      rw [hg0 (n-s) (by omega), mul_zero]
  · intro q r hq hq' hr
    simp only [hz]
    exact translateCancel N Q S p g hs hu hg0 hsum q r hq hq' hr

private theorem discrepancy (g : ℕ → ℝ) (b e q r : ℕ) (hb : 1 ≤ b) (he : b ≤ e)
    (hq : 1 ≤ q) (hr : r < q) :
    |(∑ x ∈ (Finset.Icc b e).filter (fun x => x % q=r), g x) -
      (∑ x ∈ Finset.Icc b e, g x) / (q:ℝ)| ≤
      |g b| + |g e| + ∑ x ∈ Finset.Ico b e, |g (x+1)-g x| := by
  let u := fun n : ℕ => (((n+q-r) % q:ℕ):ℝ)/(q:ℝ)
  have hqR : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have bound (n : ℕ) : |u n| ≤ 1 := by
    unfold u
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one hqR).mpr (Nat.cast_le.mpr (Nat.mod_lt _ hq).le)
  have step (n : ℕ) (hn : 1 ≤ n) :
      (if n % q=r then g n else 0) - g n / (q:ℝ) = (u (n-1)-u n)*g n := by
    let a := n-1+q-r
    have ha : n+q-r = a+1 := by unfold a; omega
    have hm : (n+q-r) % q = 0 ↔ n % q = r := by
      constructor
      · intro h
        have h' := congrArg (fun t : ℕ => (t+r) % q) h
        simp only [Nat.mod_add_mod, Nat.sub_add_cancel (show r ≤ n+q by omega),
          Nat.add_mod_right, zero_add, Nat.mod_eq_of_lt hr] at h'
        exact h'
      · intro h
        rw [show n+q-r = n+(q-r) by omega, Nat.add_mod, h,
          Nat.add_mod_mod, Nat.add_sub_of_le hr.le, Nat.mod_self]
    have hmod : (n+q-r) % q = (a % q+1) % q := by rw [ha, Nat.mod_add_mod]
    have hl := Nat.mod_lt a hq
    unfold u
    change (if n % q=r then g n else 0) - g n / (q:ℝ) =
      (((a % q:ℕ):ℝ)/q - (((n+q-r) % q:ℕ):ℝ)/q)*g n
    by_cases h : a % q+1 = q
    · have hz : (n+q-r) % q = 0 := by rw [hmod, h, Nat.mod_self]
      rw [if_pos (hm.mp hz), hz, Nat.cast_zero]
      have hc : ((a % q:ℕ):ℝ)+1 = q := by exact_mod_cast h
      field_simp
      nlinarith [congrArg (fun y : ℝ => y*g n) hc]
    · rw [Nat.mod_eq_of_lt (by omega : a % q+1 < q)] at hmod
      have hne : n % q ≠ r := fun h' => by have := hm.mpr h'; omega
      rw [if_neg hne, hmod, Nat.cast_add, Nat.cast_one]
      ring
  have tel : (∑ x ∈ Finset.Icc b e, (u (x-1)-u x)*g x) =
      u (b-1)*g b - u e*g e + ∑ x ∈ Finset.Ico b e, u x*(g (x+1)-g x) := by
    induction e, he using Nat.le_induction with
    | base => simp [sub_mul]
    | succ e he ih =>
      have h1 : Finset.Icc b (e+1) = insert (e+1) (Finset.Icc b e) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have h2 : Finset.Ico b (e+1) = insert e (Finset.Ico b e) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
      ring
  have small (n : ℕ) (v : ℝ) : |u n*v| ≤ |v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (bound n)
  rw [Finset.sum_filter, Finset.sum_div, ← Finset.sum_sub_distrib]
  have hs : (∑ x ∈ Finset.Icc b e, ((if x % q=r then g x else 0) - g x / (q:ℝ))) =
      ∑ x ∈ Finset.Icc b e, (u (x-1)-u x)*g x := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    exact step x (hb.trans (Finset.mem_Icc.mp hx).1)
  rw [hs, tel]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sub _ _).trans (add_le_add (small _ _) (small _ _))
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => small x _))

private theorem apBound (g : ℕ → ℝ) (b e q r : ℕ) (hb : 1 ≤ b) (he : b ≤ e)
    (hq : 1 ≤ q) (hr : r < q) (B : ℝ) (hB : 0 ≤ B)
    (htv : |g b| + |g e| + (∑ x ∈ Finset.Ico b e, |g (x+1)-g x|) ≤ B)
    (hsum : |∑ x ∈ Finset.Icc b e, g x| ≤ B * Real.sqrt ((e+1-b:ℕ):ℝ)) :
    |∑ x ∈ (Finset.Icc b e).filter (fun x => x % q=r), g x| ≤
      2*B*Real.sqrt (1+((e+1-b:ℕ):ℝ)/q) := by
  let d : ℝ := ((e+1-b:ℕ):ℝ)
  have hd : 0 ≤ d := by unfold d; positivity
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have hroot : 1 ≤ Real.sqrt (1+d/q) := by
    have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 1+d/q by exact le_add_of_nonneg_right (by positivity))
    simpa using h
  have hroot' : Real.sqrt d / q ≤ Real.sqrt (1+d/q) := by
    apply (div_le_iff₀ hq0).mpr
    have heq : (Real.sqrt (1+d/q)*(q:ℝ))^2 = (q:ℝ)^2+d*q := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp

    have h0 : 0 ≤ Real.sqrt (1+d/q)*(q:ℝ) := by positivity
    nlinarith only [heq, Real.sq_sqrt hd, mul_le_mul_of_nonneg_left hq1 hd,
      sq_nonneg (q:ℝ), h0, Real.sqrt_nonneg d]
  let a := ∑ x ∈ (Finset.Icc b e).filter (fun x => x % q=r), g x
  let v := (∑ x ∈ Finset.Icc b e, g x)/(q:ℝ)
  have hdiff : |a-v| ≤ B := (discrepancy g b e q r hb he hq hr).trans htv
  have hv : |v| ≤ B*Real.sqrt (1+d/q) := by
    unfold v
    rw [abs_div, abs_of_pos hq0]
    refine (div_le_div_of_nonneg_right hsum hq0.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hroot' hB
  have ha : |a| ≤ |a-v|+|v| := by simpa using abs_add_le (a-v) v
  change |a| ≤ 2*B*Real.sqrt (1+d/q)
  linarith only [ha, hdiff, hv, mul_le_mul_of_nonneg_left hroot hB]

private theorem avgEnergy (S : Finset ℕ) (p G : ℕ → ℝ) (M h : ℕ) (B : ℝ)
    (hp : ∀ s ∈ S, 0 ≤ p s) (hp1 : ∑ s ∈ S, p s = 1)
    (he : ∀ s ∈ S, (∑ x ∈ Finset.Ico 1 M, (G (x-s)-G (x-h-s))^2) ≤ B) :
    let F := fun x => ∑ s ∈ S, p s * G (x-s)
    (∑ x ∈ Finset.Ico 1 M, (F x-F (x-h))^2) ≤ B := by
  intro F
  calc
    _ ≤ ∑ x ∈ Finset.Ico 1 M, ∑ s ∈ S, p s * (G (x-s)-G (x-h-s))^2 := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [F, mul_sub, Finset.sum_sub_distrib] using
        avgSq S p (fun s => G (x-s)-G (x-h-s)) hp hp1
    _ ≤ ∑ s ∈ S, p s * B := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro s hs
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (he s hs) (hp s hs)
    _ = B := by rw [← Finset.sum_mul, hp1, one_mul]

section
variable (N₀ k : ℕ) (S : Finset ℕ) (p : ℕ → ℝ)

private def w_N : ℕ := 2^(100*k)
private def w_Q : ℕ := 2^(25*k)
private def w_L := Real.log (w_N k)
private def w_J := (Finset.range k).image (fun j => 72*k+4*j)
private def w_H : ℕ → ℕ := fun j => 2^(72*k+4*j)
private def w_P : ℕ := 2^(80*k)
private def w_cells := (w_N k)/(16*(w_P k)*k)
private def w_coord := fun (j m l : ℕ) => (w_N k)/4 + (j*(w_cells k)+m)*(w_P k) + 8*(w_H k) j*l + (w_H k) j
private def w_tent := fun (w t : ℝ) => max 0 (1 - |2*t/w-1|)
private def w_A := fun j => 1024*(w_L k)*Real.sqrt ((w_H k) j)
private def w_pulse := fun (j m l x : ℕ) =>
    let a : ℝ := (w_coord k) j m l
    let w : ℝ := ((w_H k) j:ℝ)/8
    (w_A k) j * ((w_tent) w (a-x) - (w_tent) w ((x:ℝ)-(w_N k)+a+2*(w_H k) j) - 4*(w_tent) w ((x:ℝ)-(w_N k)+a+4*(w_H k) j))
private def w_group := fun (j x : ℕ) => ∑ m ∈ Finset.range (w_cells k),
    ∑ l ∈ Finset.range ((w_P k)/(32*(w_H k) j)), (w_pulse k) j m l x
private def w_G := fun x => ∑ j ∈ Finset.range k, (w_group k) j x
private def w_F := fun x => ∑ s ∈ S, p s * (w_G k) (x-s)
private def w_B := fun d : ℕ => ∑ x ∈ Finset.Ico 1 (w_N k), (w_F k S p) x * (w_F k S p) ((w_N k)-x-d)
private def w_U := fun i : ℕ => ((w_B k S p) 0 - (w_B k S p) (2^i)) / ((2:ℝ)^i*(w_N k))
private def w_g := fun (s x : ℕ) => (w_G k) (x-s) - (w_G k) (x-1-s)
private def w_valid := fun j m l => j < k ∧ m < (w_cells k) ∧ l < (w_P k)/(32*(w_H k) j)
private def w_base := fun j m => (w_N k)/4 + (j*(w_cells k)+m)*(w_P k)
private def w_loc := fun j m l x => (w_coord k) j m l ≤ x + (w_H k) j ∧ x ≤ (w_coord k) j m l + 4*(w_H k) j
private def w_near := fun (a : ℝ) => Finset.Icc (⌊a⌋₊-1) (⌊a⌋₊+2)
private def w_knots := fun (a w : ℝ) => (w_near) a ∪ (w_near) (a+w/2) ∪ (w_near) (a+w)
private def w_dp := fun (s j m l x : ℕ) => (w_pulse k) j m l (x-s) - (w_pulse k) j m l (x-1-s)
private def w_cost := fun (h j : ℕ) => min ((w_H k) j:ℝ) ((h:ℝ)^2/(w_H k) j)
private def w_dyad := fun d : ℕ => d = 0 ∨ ∃ i : ℕ, d = 2^i
private def w_ltArm := fun j m l (x : ℕ) => (w_tent) (((w_H k) j:ℝ)/8) (((w_coord k) j m l:ℝ)-x)
private def w_rtArm := fun j m l (b x : ℕ) => (w_tent) (((w_H k) j:ℝ)/8) ((x:ℝ)-(w_N k)+(w_coord k) j m l+b*(w_H k) j)
private def w_left := fun j m l x => (w_A k) j * (w_ltArm k) j m l x
private def w_right := fun j m l x => (w_A k) j * ((w_rtArm k) j m l 2 x + 4*(w_rtArm k) j m l 4 x)
private def w_total := fun (f : ℕ → ℕ → ℕ → ℝ) => ∑ j ∈ Finset.range k, ∑ m ∈ Finset.range (w_cells k),
      ∑ l ∈ Finset.range ((w_P k)/(32*(w_H k) j)), f j m l
private def w_X := fun x => (w_total k) (fun j m l => (w_left k) j m l x)
private def w_Y := fun x => (w_total k) (fun j m l => (w_right k) j m l x)
private def w_cross := fun d s t => ∑ x ∈ Finset.Ico 1 (w_N k), (w_X k) (x-s)*(w_Y k) ((w_N k)-x-d-t)
private def w_kernel := fun (j m l s t x : ℕ) =>
    ((w_A k) j)^2 * (w_ltArm k) j m l (x-s) * (w_tent) (((w_H k) j:ℝ)/8) (((w_coord k) j m l:ℝ)-x-t)
private def w_mass := fun (j s t : ℕ) => ∑ m ∈ Finset.range (w_cells k), ∑ l ∈ Finset.range ((w_P k)/(32*(w_H k) j)),
      ∑ x ∈ Finset.Ico 1 (w_N k), (w_kernel k) j m l s t x
variable (hk0 : N₀+100 < k) (hkdef : k = 2^(N₀+100))
    (hs : ∀ s ∈ S, s ≤ (2^(25*k):ℕ)^2 ∧ 0 ≤ p s) (hp1 : ∑ s ∈ S, p s = 1)
include hk0 hkdef hs hp1

private theorem aux_hP :
  64*(w_P k) ≤ (w_N k) := by
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega

  change (2:ℕ)^6 * (w_P k) ≤ (w_N k)
  unfold w_P w_N
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)
private theorem aux_hqP :
  (w_Q k)^2 ≤ (w_P k) := by
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega

  unfold w_Q w_P
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)
private theorem aux_hP0 :
  0 < (w_P k) := by
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  unfold w_P; positivity
private theorem aux_hH0 :
  ∀ (j : ℕ), 0 < (w_H k) j := by
  intro j
  unfold w_H; positivity
private theorem aux_hHP :
  ∀ (j : ℕ) (hj' : j < k), 32*(w_H k) j ≤ (w_P k) := by
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j hj'

  change 2^5 * 2^(72*k+4*j) ≤ (2:ℕ)^(80*k)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)
private theorem aux_hQH :
  ∀ (j : ℕ), 128*(w_Q k)^2 ≤ (w_H k) j := by
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j

  change 2^7 * (2^(25*k))^2 ≤ (2:ℕ)^(72*k+4*j)
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)
private theorem aux_hcoord :
  ∀ (j m l : ℕ) (hj' : j < k) (hm : m < (w_cells k)) (hl : l < (w_P k)/(32*(w_H k) j)), (w_N k)/4 + (w_H k) j ≤ (w_coord k) j m l ∧ 16*((w_coord k) j m l + 4*(w_H k) j) ≤ 5*(w_N k) := by
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j m l hj' hm hl

  have hm' : j*(w_cells k)+m+1 ≤ k*(w_cells k) := by
    have := Nat.mul_le_mul_right (w_cells k) (show j+1 ≤ k by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hmc : 16*((j*(w_cells k)+m+1)*(w_P k)) ≤ (w_N k) := by
    calc
      _ ≤ 16*((k*(w_cells k))*(w_P k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm')
      _ = 16*(w_P k)*k*(w_cells k) := by ring
      _ ≤ (w_N k) := Nat.mul_div_le (w_N k) (16*(w_P k)*k)
  have hl' : 32*(w_H k) j*(l+1) ≤ (w_P k) :=
    (Nat.mul_le_mul_left _ hl).trans (Nat.mul_div_le (w_P k) (32*(w_H k) j))
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hl'
  rw [Nat.add_mul, Nat.one_mul] at hmc
  unfold w_coord
  rw [Nat.mul_assoc 8]
  omega
private theorem aux_tentZero :
  ∀ (w t : ℝ) (hw : 0 < w) (ht : t ≤ 0 ∨ w ≤ t), (w_tent) w t = 0 := by
  intro w t hw ht

  unfold w_tent
  apply max_eq_left
  rcases ht with h | h
  · have h' : 2*t/w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    linarith [neg_le_abs (2*t/w-1)]
  · have h' : 2 ≤ 2*t/w := (le_div_iff₀ hw).mpr (by linarith)
    linarith [le_abs_self (2*t/w-1)]
private theorem aux_outside :
  ∀ (n : ℕ) (hn : 5*n ≤ (w_N k) ∨ 5*(w_N k) ≤ 6*n), (w_G k) n = 0 := by
  have hP := aux_hP N₀ k S p hk0 hkdef hs hp1
  have hqP := aux_hqP N₀ k S p hk0 hkdef hs hp1
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hcoord := aux_hcoord N₀ k S p hk0 hkdef hs hp1
  have tentZero := aux_tentZero N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro n hn

  unfold w_G
  apply Finset.sum_eq_zero
  intro j hj'
  have hjk := Finset.mem_range.mp hj'
  unfold w_group
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro l hl
  obtain ⟨ha, hb⟩ := hcoord j m l hjk (Finset.mem_range.mp hm) (Finset.mem_range.mp hl)
  have hw : 0 < ((w_H k) j:ℝ)/8 := by have := hH0 j; positivity
  have a1 : ((w_N k):ℝ) + 4*((w_H k) j:ℝ) ≤ 4*((w_coord k) j m l:ℝ) + 3 := by
    exact_mod_cast (show (w_N k)+4*(w_H k) j ≤ 4*(w_coord k) j m l + 3 by omega)
  have a2 : 16*(((w_coord k) j m l:ℝ) + 4*((w_H k) j:ℝ)) ≤ 5*((w_N k):ℝ) := by exact_mod_cast hb
  have nn : (16:ℝ) ≤ (w_N k) := by exact_mod_cast hN
  have hh : (0:ℝ) < (w_H k) j := by exact_mod_cast hH0 j
  have hnl : 5*(n:ℝ) ≤ (w_N k) ∨ 5*((w_N k):ℝ) ≤ 6*(n:ℝ) := by exact_mod_cast hn
  have t1 : (w_tent) (((w_H k) j:ℝ)/8) (((w_coord k) j m l:ℝ)-n) = 0 := by
    apply tentZero _ _ hw
    rcases hnl with h | h
    · right; linarith only [a1, h, nn, hh]
    · left; linarith only [a2, h, nn, hh]
  have t2 (b : ℝ) (hb1 : 2 ≤ b) (hb2 : b ≤ 4) :
      (w_tent) (((w_H k) j:ℝ)/8) ((n:ℝ)-(w_N k)+(w_coord k) j m l+b*(w_H k) j) = 0 := by
    apply tentZero _ _ hw
    rcases hnl with h | h
    · left
      linarith only [a2, h, nn, mul_le_mul_of_nonneg_right hb2 hh.le]
    · right
      have nn' : (100:ℝ) ≤ (w_N k) := by exact_mod_cast (show 100 ≤ (w_N k) by omega)
      linarith only [a1, h, nn', hh, mul_le_mul_of_nonneg_right hb1 hh.le]
  simp only [w_pulse, t1, t2 2 le_rfl (by norm_num), t2 4 (by norm_num) le_rfl, mul_zero, sub_zero]
private theorem aux_hLpos :
  0 < (w_L k) := by
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega

  exact  Real.log_pos (by exact_mod_cast (show 1 < (w_N k) by omega))
private theorem aux_hLmax :
  (w_L k) ≤ 100*(k:ℝ) := by
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega

  change Real.log ((2^(100*k):ℕ):ℝ) ≤ _
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  exact mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
private theorem aux_hslope :
  ∀ (w u v : ℝ) (hw : 0 < w), |(w_tent) w u - (w_tent) w v| ≤ 2*|u-v|/w := by
  intro w u v hw

  have hab : |(1 - |2*u/w-1|) - (1 - |2*v/w-1|)| ≤ 2*|u-v|/w := by
    rw [show (1 - |2*u/w-1|) - (1 - |2*v/w-1|) = |2*v/w-1| - |2*u/w-1| by ring]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [show 2*v/w-1-(2*u/w-1) = 2*(v-u)/w by ring, abs_div, abs_mul,
      abs_of_pos hw, abs_of_pos (by norm_num : (0:ℝ)<2), abs_sub_comm v u]
  unfold w_tent
  rw [abs_le] at hab ⊢
  have h0 : 0 ≤ 2*|u-v|/w := by positivity
  rcases le_total 0 (1-|2*u/w-1|) with hu | hu <;>
    rcases le_total 0 (1-|2*v/w-1|) with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]; exact hab
  · rw [max_eq_right hu, max_eq_left hv]; constructor <;> linarith only [hu,hv,hab,h0]
  · rw [max_eq_left hu, max_eq_right hv]; constructor <;> linarith only [hu,hv,hab,h0]
  · rw [max_eq_left hu, max_eq_left hv]; constructor <;> linarith only [h0]
private theorem aux_hpulse :
  ∀ (j m l x y : ℕ), |(w_pulse k) j m l x - (w_pulse k) j m l y| ≤
        (98304*(w_L k)/Real.sqrt ((w_H k) j))*|(x:ℝ)-y| := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have hslope := aux_hslope N₀ k S p hk0 hkdef hs hp1
  intro j m l x y

  let a : ℝ := (w_coord k) j m l
  let w : ℝ := ((w_H k) j:ℝ)/8
  have hh : (0:ℝ) < (w_H k) j := by exact_mod_cast hH0 j
  have hw : 0 < w := by unfold w; positivity
  have hl := hslope w (a-x) (a-y) hw
  rw [show a-x-(a-y) = (y:ℝ)-x by ring, abs_sub_comm (y:ℝ)] at hl
  have hr (b : ℝ) := hslope w ((x:ℝ)-(w_N k)+a+b*(w_H k) j) ((y:ℝ)-(w_N k)+a+b*(w_H k) j) hw
  have hr' (b : ℝ) : |(w_tent) w ((x:ℝ)-(w_N k)+a+b*(w_H k) j) - (w_tent) w ((y:ℝ)-(w_N k)+a+b*(w_H k) j)| ≤
      2*|(x:ℝ)-y|/w := by
    have h := hr b
    rw [show (x:ℝ)-(w_N k)+a+b*(w_H k) j-((y:ℝ)-(w_N k)+a+b*(w_H k) j) = (x:ℝ)-y by ring] at h
    exact h
  have h2 := hr' 2
  have h4 := hr' 4
  rw [abs_le] at hl h2 h4
  have ha : 0 ≤ (w_A k) j := by unfold w_A; positivity
  unfold w_pulse
  dsimp only
  rw [← mul_sub, abs_mul, abs_of_nonneg ha]
  refine le_trans (b := w_A k j * (6*(2*|(x:ℝ)-y|/w))) (mul_le_mul_of_nonneg_left ?_ ha) ?_
  · change |((w_tent) w (a-x) - (w_tent) w ((x:ℝ)-(w_N k)+a+2*(w_H k) j) - 4*(w_tent) w ((x:ℝ)-(w_N k)+a+4*(w_H k) j)) -
      ((w_tent) w (a-y) - (w_tent) w ((y:ℝ)-(w_N k)+a+2*(w_H k) j) - 4*(w_tent) w ((y:ℝ)-(w_N k)+a+4*(w_H k) j))| ≤ _
    rw [abs_le]
    constructor <;> linarith only [hl,h2,h4]
  · apply le_of_eq
    unfold w_A w
    have ht : 0 < Real.sqrt ((w_H k) j) := Real.sqrt_pos.2 hh
    field_simp
    rw [Real.sq_sqrt hh.le]
    ring
private theorem aux_hsize :
  ∀ (j : ℕ), 2^(36*k) ≤ Real.sqrt ((w_H k) j) := by
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j

  have he : ((2:ℝ)^(36*k))^2 ≤ (w_H k) j := by
    rw [← pow_mul]
    unfold w_H
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr he
private theorem aux_hcoeff :
  ∀ (j : ℕ), 98304*(w_L k) / Real.sqrt ((w_H k) j) ≤ 1 / (2:ℝ)^(30*k) := by
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have hLmax := aux_hLmax N₀ k S p hk0 hkdef hs hp1
  have hsize := aux_hsize N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j

  have hs' := hsize j
  have hr : 0 < Real.sqrt ((w_H k) j) := lt_of_lt_of_le (by positivity) hs'
  apply (div_le_div_iff₀ hr (by positivity : (0:ℝ) < 2^(30*k))).mpr
  rw [one_mul]
  have hx : 100*(k:ℝ) ≤ (2:ℝ)^(7+k) := by
    rw [pow_add]
    have hlt : (k:ℝ) < (2:ℝ)^k := by exact_mod_cast (show k < 2^k from Nat.lt_two_pow_self)
    linarith
  calc
    _ ≤ ((2:ℝ)^17 * 2^(7+k))*2^(30*k) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (by norm_num) (hLmax.trans hx) hLpos.le (by positivity)
    _ ≤ 2^(36*k) := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := hs'
private theorem aux_hcount :
  ∀ (j : ℕ), k*(w_cells k)*((w_P k)/(32*(w_H k) j)) ≤ 2^(28*k) := by
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j

  have ha : k*(w_cells k)*(w_P k) ≤ (w_N k) := by
    have h := Nat.mul_div_le (w_N k) (16*(w_P k)*k)
    change 16*(w_P k)*k*(w_cells k) ≤ (w_N k) at h
    nlinarith only [h, Nat.zero_le (k*(w_cells k)*(w_P k))]
  have hb : (w_H k) j*((w_P k)/(32*(w_H k) j)) ≤ (w_P k) := by
    have h := Nat.mul_div_le (w_P k) (32*(w_H k) j)
    nlinarith only [h, Nat.zero_le ((w_H k) j*((w_P k)/(32*(w_H k) j)))]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^(72*k) by positivity)
  calc
    _ ≤ (w_H k) j * (k*(w_cells k)*((w_P k)/(32*(w_H k) j))) := by
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega : 72*k ≤ 72*k+4*j))
    _ = k*(w_cells k)*((w_H k) j*((w_P k)/(32*(w_H k) j))) := by ring
    _ ≤ k*(w_cells k)*(w_P k) := Nat.mul_le_mul_left _ hb
    _ ≤ (w_N k) := ha
    _ = _ := by unfold w_N; rw [← pow_add, show 72*k+28*k = 100*k by omega]
private theorem aux_globalSum :
  ∀ (f : ℕ → ℕ → ℕ → ℝ) (D : ℝ) (hd : 0 ≤ D)
      (hf : ∀ j m l, |f j m l| ≤ D/(2:ℝ)^(30*k)), |∑ j ∈ Finset.range k, ∑ m ∈ Finset.range (w_cells k),
        ∑ l ∈ Finset.range ((w_P k)/(32*(w_H k) j)), f j m l| ≤ D := by
  have hcount := aux_hcount N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro f D hd hf

  have hkR : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range k, D/(k:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _m ∈ Finset.range (w_cells k), ∑ _l ∈ Finset.range ((w_P k)/(32*(w_H k) j)), D/(2:ℝ)^(30*k) := by
          apply Finset.sum_le_sum
          intro m _
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun l _ => hf j m l))
        _ ≤ D/(k:ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hc : (k:ℝ)*(w_cells k)*(((w_P k)/(32*(w_H k) j):ℕ):ℝ) ≤ (2:ℝ)^(30*k) := by
            exact_mod_cast (hcount j).trans (Nat.pow_le_pow_right (by omega) (by omega : 28*k ≤ 30*k))
          rw [← mul_div_assoc, ← mul_div_assoc]
          apply (div_le_div_iff₀ (by positivity) hkR).mpr
          linarith only [mul_le_mul_of_nonneg_left hc hd]
    _ = D := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
private theorem aux_unit :
  ∀ (n : ℕ), |(w_G k) n-(w_G k) (n-1)| ≤ 1 := by
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have hpulse := aux_hpulse N₀ k S p hk0 hkdef hs hp1
  have hcoeff := aux_hcoeff N₀ k S p hk0 hkdef hs hp1
  have globalSum := aux_globalSum N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro n

  simp only [w_G,w_group, ← Finset.sum_sub_distrib]
  apply globalSum (fun j m l => (w_pulse k) j m l n - (w_pulse k) j m l (n-1)) 1 zero_le_one
  intro j m l
  refine (hpulse j m l n (n-1)).trans ?_
  have hn : |(n:ℝ)-((n-1:ℕ):ℝ)| ≤ 1 := by
    cases n with
    | zero => simp
    | succ n => simp
  exact (mul_le_of_le_one_right (by positivity) hn).trans (hcoeff j)
private theorem aux_localize :
  ∀ (j m l x : ℕ) (hv : (w_valid k) j m l) (hne : (w_pulse k) j m l x ≠ 0), (2*x < (w_N k) ∧ (w_loc k) j m l x) ∨ ((w_N k) < 2*x ∧ x ≤ (w_N k) ∧ (w_loc k) j m l ((w_N k)-x)) := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hcoord := aux_hcoord N₀ k S p hk0 hkdef hs hp1
  have tentZero := aux_tentZero N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j m l x hv hne

  obtain ⟨ha,hb⟩ := hcoord j m l hv.1 hv.2.1 hv.2.2
  have hh : (0:ℝ) < (w_H k) j := by exact_mod_cast hH0 j
  have hw : 0 < ((w_H k) j:ℝ)/8 := by positivity
  have hin (t : ℝ) (ht : (w_tent) (((w_H k) j:ℝ)/8) t ≠ 0) : 0 < t ∧ t < ((w_H k) j:ℝ)/8 := by
    constructor
    · exact lt_of_not_ge (fun h => ht (tentZero _ _ hw (Or.inl h)))
    · exact lt_of_not_ge (fun h => ht (tentZero _ _ hw (Or.inr h)))
  by_cases h1 : (w_tent) (((w_H k) j:ℝ)/8) (((w_coord k) j m l:ℝ)-x) = 0
  · have hright (b : ℝ) (hb1 : 2 ≤ b) (hb2 : b ≤ 4)
        (ht : (w_tent) (((w_H k) j:ℝ)/8) ((x:ℝ)-(w_N k)+(w_coord k) j m l+b*(w_H k) j) ≠ 0) :
        (w_N k) < 2*x ∧ x ≤ (w_N k) ∧ (w_loc k) j m l ((w_N k)-x) := by
      have ht' := hin _ ht
      have hle : (w_N k) ≤ x + (w_coord k) j m l + 4*(w_H k) j := by
        exact_mod_cast (show ((w_N k):ℝ) ≤ x + ((w_coord k) j m l:ℝ) + 4*(w_H k) j by
          linarith only [ht', mul_le_mul_of_nonneg_right hb2 hh.le])
      have hge : x + (w_coord k) j m l ≤ (w_N k) := by
        exact_mod_cast (show (x:ℝ) + (w_coord k) j m l ≤ (w_N k) by
          linarith only [ht', hh, mul_le_mul_of_nonneg_right hb1 hh.le])
      unfold w_loc
      omega
    right
    by_cases h2 : (w_tent) (((w_H k) j:ℝ)/8) ((x:ℝ)-(w_N k)+(w_coord k) j m l+2*(w_H k) j) = 0
    · apply hright 4 (by norm_num) le_rfl
      intro h4
      exact hne (by simp [w_pulse,h1,h2,h4])
    · exact hright 2 le_rfl (by norm_num) h2
  · have ht := hin _ h1
    have hx : x ≤ (w_coord k) j m l := by exact_mod_cast (show (x:ℝ) ≤ (w_coord k) j m l by linarith only [ht])
    have hx' : (w_coord k) j m l ≤ x + (w_H k) j := by
      exact_mod_cast (show ((w_coord k) j m l:ℝ) ≤ x + ((w_H k) j:ℝ) by linarith only [ht,hh])
    left
    unfold w_loc
    omega
private theorem aux_inCell :
  ∀ (j m l x : ℕ) (hv : (w_valid k) j m l) (hx : (w_loc k) j m l x), (w_base k) j m ≤ x ∧ 4*x ≤ 4*(w_base k) j m + (w_P k) := by
  have hP := aux_hP N₀ k S p hk0 hkdef hs hp1
  have hqP := aux_hqP N₀ k S p hk0 hkdef hs hp1
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j m l x hv hx

  have hl : 32*(w_H k) j*(l+1) ≤ (w_P k) :=
    (Nat.mul_le_mul_left _ hv.2.2).trans (Nat.mul_div_le (w_P k) (32*(w_H k) j))
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at hl
  unfold w_loc w_coord at hx
  simp only [Nat.mul_assoc 8] at hx
  unfold w_base
  omega
private theorem aux_sameCell :
  ∀ (j m j' m' x y : ℕ) (hm : m < (w_cells k)) (hm' : m' < (w_cells k))
      (hx : (w_base k) j m ≤ x ∧ 4*x ≤ 4*(w_base k) j m + (w_P k))
      (hy : (w_base k) j' m' ≤ y ∧ 4*y ≤ 4*(w_base k) j' m' + (w_P k))
      (hxy : 2*x ≤ 2*y+(w_P k) ∧ 2*y ≤ 2*x+(w_P k)), j = j' ∧ m = m' := by
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j m j' m' x y hm hm' hx hy hxy

  unfold w_base at hx hy
  have eq : j*(w_cells k)+m = j'*(w_cells k)+m' := by
    rcases lt_trichotomy (j*(w_cells k)+m) (j'*(w_cells k)+m') with hl | he | hg
    · have h := Nat.mul_le_mul_right (w_P k) (show j*(w_cells k)+m+1 ≤ j'*(w_cells k)+m' from hl)
      rw [Nat.add_mul, one_mul] at h
      omega
    · exact he
    · have h := Nat.mul_le_mul_right (w_P k) (show j'*(w_cells k)+m'+1 ≤ j*(w_cells k)+m from hg)
      rw [Nat.add_mul, one_mul] at h
      omega
  rcases lt_trichotomy j j' with hl | he | hg
  · have h := Nat.mul_le_mul_right (w_cells k) (show j+1 ≤ j' from hl)
    rw [Nat.add_mul, one_mul] at h
    omega
  · subst j'
    omega
  · have h := Nat.mul_le_mul_right (w_cells k) (show j'+1 ≤ j from hg)
    rw [Nat.add_mul, one_mul] at h
    omega
private theorem aux_unique :
  ∀ (j m l j' m' l' x : ℕ) (hv : (w_valid k) j m l) (hv' : (w_valid k) j' m' l')
      (hx : (w_pulse k) j m l x ≠ 0) (hx' : (w_pulse k) j' m' l' x ≠ 0), j = j' ∧ m = m' ∧ l = l' := by
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have localize := aux_localize N₀ k S p hk0 hkdef hs hp1
  have inCell := aux_inCell N₀ k S p hk0 hkdef hs hp1
  have sameCell := aux_sameCell N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j m l j' m' l' x hv hv' hx hx'

  have hloc : ∃ y, (w_loc k) j m l y ∧ (w_loc k) j' m' l' y := by
    rcases localize j m l x hv hx with ⟨h1,h2⟩ | ⟨h1,_,h2⟩
    · rcases localize j' m' l' x hv' hx' with ⟨h3,h4⟩ | ⟨h3,_,h4⟩
      · exact ⟨x,h2,h4⟩
      · omega
    · rcases localize j' m' l' x hv' hx' with ⟨h3,h4⟩ | ⟨h3,_,h4⟩
      · omega
      · exact ⟨(w_N k)-x,h2,h4⟩
  obtain ⟨y,hy,hy'⟩ := hloc
  obtain ⟨rfl,rfl⟩ := sameCell j m j' m' y y hv.2.1 hv'.2.1 (inCell _ _ _ _ hv hy)
    (inCell _ _ _ _ hv' hy') (by omega)
  refine ⟨rfl,rfl,?_⟩
  unfold w_loc w_coord at hy hy'
  have hh := hH0 j
  rcases lt_trichotomy l l' with h | h | h
  · have hh' := Nat.mul_le_mul_left (8*(w_H k) j) (show l+1 ≤ l' from h)
    rw [Nat.mul_add, Nat.mul_one] at hh'
    omega
  · exact h
  · have hh' := Nat.mul_le_mul_left (8*(w_H k) j) (show l'+1 ≤ l from h)
    rw [Nat.mul_add, Nat.mul_one] at hh'
    omega
private theorem aux_onePulse :
  ∀ (j x : ℕ) (hj' : j < k) (hx : (w_group k) j x ≠ 0), ∃ m l, (w_valid k) j m l ∧ (w_pulse k) j m l x ≠ 0 ∧ (w_group k) j x = (w_pulse k) j m l x := by
  have unique := aux_unique N₀ k S p hk0 hkdef hs hp1
  intro j x hj' hx

  unfold w_group at hx ⊢
  obtain ⟨m, hm, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨l, hl, hl'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm'
  have hv : (w_valid k) j m l := ⟨hj',Finset.mem_range.mp hm,Finset.mem_range.mp hl⟩
  refine ⟨m,l,hv,hl',?_⟩
  rw [Finset.sum_eq_single_of_mem m hm]
  · apply Finset.sum_eq_single_of_mem l hl
    intro l' hl2 hne
    by_contra hn
    exact hne (unique j m l' j m l x ⟨hj', hv.2.1, Finset.mem_range.mp hl2⟩ hv hn hl').2.2
  · intro m' hm2 hne
    apply Finset.sum_eq_zero
    intro l' hl2
    by_contra hn
    exact hne (unique j m' l' j m l x ⟨hj',Finset.mem_range.mp hm2,Finset.mem_range.mp hl2⟩ hv hn hl').2.1
private theorem aux_oneGroup :
  ∀ (x : ℕ) (hx : (w_G k) x ≠ 0), ∃ j, j < k ∧ (w_group k) j x ≠ 0 ∧ (w_G k) x = (w_group k) j x := by
  have unique := aux_unique N₀ k S p hk0 hkdef hs hp1
  have onePulse := aux_onePulse N₀ k S p hk0 hkdef hs hp1
  intro x hx

  unfold w_G at hx ⊢
  obtain ⟨j,hj',hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  have hjk := Finset.mem_range.mp hj'
  refine ⟨j,hjk,hne,?_⟩
  apply Finset.sum_eq_single_of_mem j hj'
  intro i hi hij
  by_contra hn
  obtain ⟨m,l,hv,hp',_⟩ := onePulse i x (Finset.mem_range.mp hi) hn
  obtain ⟨m',l',hv',hp'',_⟩ := onePulse j x hjk hne
  exact hij (unique i m l j m' l' x hv hv' hp' hp'').1
private theorem aux_htBound :
  ∀ (w t : ℝ), 0 ≤ (w_tent) w t ∧ (w_tent) w t ≤ 1 := by
  intro w t

  exact ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (abs_nonneg _))⟩
private theorem aux_pulseSize :
  ∀ (j m l x : ℕ), |(w_pulse k) j m l x| ≤ 6*(w_A k) j := by
  have htBound := aux_htBound N₀ k S p hk0 hkdef hs hp1
  intro j m l x

  let a : ℝ := (w_coord k) j m l
  let w : ℝ := ((w_H k) j:ℝ)/8
  have h1 := htBound w (a-x)
  have h2 := htBound w ((x:ℝ)-(w_N k)+a+2*(w_H k) j)
  have h4 := htBound w ((x:ℝ)-(w_N k)+a+4*(w_H k) j)
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have hA : 0 ≤ (w_A k) j := by unfold w_A; positivity
  change |(w_A k) j*((w_tent) w (a-x)-(w_tent) w ((x:ℝ)-(w_N k)+a+2*(w_H k) j)-4*(w_tent) w ((x:ℝ)-(w_N k)+a+4*(w_H k) j))| ≤ _
  rw [abs_mul, abs_of_nonneg hA, mul_comm 6]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h4]
private theorem aux_groupSize :
  ∀ (j x : ℕ) (hj' : j < k), |(w_group k) j x| ≤ 6*(w_A k) j := by
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have onePulse := aux_onePulse N₀ k S p hk0 hkdef hs hp1
  have pulseSize := aux_pulseSize N₀ k S p hk0 hkdef hs hp1
  intro j x hj'

  by_cases hx : (w_group k) j x = 0
  · rw [hx, abs_zero]; unfold w_A; positivity
  obtain ⟨m,l,_,_,he⟩ := onePulse j x hj' hx
  rw [he]
  exact pulseSize _ _ _ _
private theorem aux_groupLip :
  ∀ (j x y : ℕ) (hj' : j < k), |(w_group k) j x-(w_group k) j y| ≤ 2*((98304*(w_L k)/Real.sqrt ((w_H k) j))*|(x:ℝ)-y|) := by
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have hpulse := aux_hpulse N₀ k S p hk0 hkdef hs hp1
  have unique := aux_unique N₀ k S p hk0 hkdef hs hp1
  have onePulse := aux_onePulse N₀ k S p hk0 hkdef hs hp1
  intro j x y hj'

  let D := (98304*(w_L k)/Real.sqrt ((w_H k) j))*|(x:ℝ)-y|
  have hd : 0 ≤ D := by unfold D; positivity
  have aux (u v : ℕ) (h : |(u:ℝ)-v| = |(x:ℝ)-y|) (hu : (w_group k) j u ≠ 0) :
      |(w_group k) j u| ≤ D ∨ |(w_group k) j u-(w_group k) j v| ≤ D := by
    obtain ⟨m,l,hv,hn,he⟩ := onePulse j u hj' hu
    have hl := hpulse j m l u v
    rw [h, ← he] at hl
    by_cases hz : (w_pulse k) j m l v = 0
    · left; rw [hz, sub_zero] at hl; exact hl
    right
    have hev : (w_group k) j v = (w_pulse k) j m l v := by
      unfold w_group
      rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hv.2.1)]
      · apply Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr hv.2.2)
        intro a ha han
        by_contra hne
        exact han (unique j m a j m l v ⟨hj',hv.2.1,Finset.mem_range.mp ha⟩ hv hne hz).2.2
      · intro b hb hbn
        apply Finset.sum_eq_zero
        intro a ha
        by_contra hne
        exact hbn (unique j b a j m l v ⟨hj',Finset.mem_range.mp hb,Finset.mem_range.mp ha⟩ hv hne hz).2.1
    rw [hev]
    exact hl
  have hxy : |(w_group k) j x| ≤ D ∨ |(w_group k) j x-(w_group k) j y| ≤ D := by
    by_cases h : (w_group k) j x = 0
    · left; rwa [h, abs_zero]
    exact aux x y rfl h
  have hyx : |(w_group k) j y| ≤ D ∨ |(w_group k) j y-(w_group k) j x| ≤ D := by
    by_cases h : (w_group k) j y = 0
    · left; rwa [h, abs_zero]
    exact aux y x (abs_sub_comm _ _) h
  rw [abs_sub_comm ((w_group k) j y)] at hyx
  change _ ≤ 2*D
  rcases hxy with a | a <;> rcases hyx with b | b <;>
    linarith only [hd,a,b,abs_sub ((w_group k) j x) ((w_group k) j y)]
private theorem aux_groupHolder :
  ∀ (j x y : ℕ) (hj' : j < k), |(w_group k) j x-(w_group k) j y| ≤ 196608*(w_L k)*Real.sqrt |(x:ℝ)-y| := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have groupSize := aux_groupSize N₀ k S p hk0 hkdef hs hp1
  have groupLip := aux_groupLip N₀ k S p hk0 hkdef hs hp1
  intro j x y hj'

  let d := |(x:ℝ)-y|
  have hd : 0 ≤ d := abs_nonneg _
  have hh : (0:ℝ) < (w_H k) j := by exact_mod_cast hH0 j
  have hr : 0 < Real.sqrt ((w_H k) j) := Real.sqrt_pos.2 hh
  rcases le_total d ((w_H k) j:ℝ) with h | h
  · refine (groupLip j x y hj').trans ?_
    have he : d ≤ Real.sqrt d * Real.sqrt ((w_H k) j) := by
      calc
        _ = Real.sqrt d * Real.sqrt d := (Real.mul_self_sqrt hd).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg _)
    change 2*(98304*(w_L k)/Real.sqrt ((w_H k) j)*d) ≤ 196608*(w_L k)*Real.sqrt d
    rw [div_mul_eq_mul_div, ← mul_div_assoc]
    apply (div_le_iff₀ hr).mpr
    linarith only [mul_le_mul_of_nonneg_left he hLpos.le]
  · refine (abs_sub _ _).trans ((add_le_add (groupSize j x hj') (groupSize j y hj')).trans ?_)
    unfold w_A
    change _ ≤ 196608*(w_L k)*Real.sqrt d
    linarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hLpos.le,
      mul_nonneg hLpos.le (Real.sqrt_nonneg d)]
private theorem aux_hLmin :
  (k:ℝ) ≤ (w_L k) := by
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega

  change (k:ℝ) ≤ Real.log ((2^(100*k):ℕ):ℝ)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  push_cast
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith
  nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k), Nat.cast_nonneg (α := ℝ) k]
private theorem aux_interval :
  let C : ℝ := 2^100
  ∀ (s b e : ℕ) (hb : 1 ≤ b) (he : b ≤ e), |∑ x ∈ Finset.Icc b e, (w_g k) s x| ≤ C/2*(w_L k)^2 * Real.sqrt ((e+1-b:ℕ):ℝ) := by
  intro C
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have groupHolder := aux_groupHolder N₀ k S p hk0 hkdef hs hp1
  have hLmin := aux_hLmin N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro s b e hb he

  have hi : Finset.Icc b e = Finset.Ioc (e-(e+1-b)) e := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [hi]
  have hw := window (fun x => (w_G k) (x-s)) (e+1-b) e
  change (∑ x ∈ Finset.Ioc (e-(e+1-b)) e, (w_g k) s x) = (w_G k) (e-s)-(w_G k) (e-(e+1-b)-s) at hw
  rw [hw]
  let u := e-s
  let v := e-(e+1-b)-s
  have huv : |(u:ℝ)-v| ≤ ((e+1-b:ℕ):ℝ) := by
    have hvu : v ≤ u := by unfold u v; omega
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hvu)), ← Nat.cast_sub hvu]
    exact Nat.cast_le.mpr (by unfold u v; omega)
  change |(w_G k) u-(w_G k) v| ≤ _
  unfold w_G
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range k, 196608*(w_L k)*Real.sqrt ((e+1-b:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro j hj'
      exact (groupHolder j u v (Finset.mem_range.mp hj')).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huv) (by positivity))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      unfold C
      linarith only [mul_le_mul_of_nonneg_right hLmin hLpos.le, sq_nonneg (w_L k)]
private theorem aux_linearTent :
  ∀ (w a b c : ℝ) (hw : 0 < w) (he : a+c = 2*b)
      (h : (a ≤ 0 ∧ b ≤ 0 ∧ c ≤ 0) ∨
        (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 2*a ≤ w ∧ 2*b ≤ w ∧ 2*c ≤ w) ∨
        (w ≤ 2*a ∧ w ≤ 2*b ∧ w ≤ 2*c ∧ a ≤ w ∧ b ≤ w ∧ c ≤ w) ∨
        (w ≤ a ∧ w ≤ b ∧ w ≤ c)), (w_tent) w a + (w_tent) w c = 2*(w_tent) w b := by
  have tentZero := aux_tentZero N₀ k S p hk0 hkdef hs hp1
  intro w a b c hw he h

  have rise (x : ℝ) (h0 : 0 ≤ x) (h1 : 2*x ≤ w) : (w_tent) w x = 2*x/w := by
    unfold w_tent
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hw).mpr h1)), sub_neg_eq_add,
      show 1+(2*x/w-1) = 2*x/w by ring, max_eq_right (by positivity)]
  have fall (x : ℝ) (h0 : w ≤ 2*x) (h1 : x ≤ w) : (w_tent) w x = 2-2*x/w := by
    unfold w_tent
    have hl : 2*x/w ≤ 2 := (div_le_iff₀ hw).mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div hw).mpr h0)),
      show 1-(2*x/w-1) = 2-2*x/w by ring, max_eq_right (sub_nonneg.mpr hl)]
  rcases h with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc,ha',hb',hc'⟩ | ⟨ha,hb,hc,ha',hb',hc'⟩ | ⟨ha,hb,hc⟩
  · rw [tentZero _ _ hw (.inl ha), tentZero _ _ hw (.inl hb), tentZero _ _ hw (.inl hc)]
    ring
  · rw [rise a ha ha', rise b hb hb', rise c hc hc']
    field_simp
    linarith only [he]
  · rw [fall a ha ha', fall b hb hb', fall c hc hc']
    field_simp
    linarith only [he]
  · rw [tentZero _ _ hw (.inr ha), tentZero _ _ hw (.inr hb), tentZero _ _ hw (.inr hc)]
    ring
private theorem aux_tentAway :
  ∀ (w a b c : ℝ) (hw : 0 < w) (he : a+c = 2*b)
      (ha : |a-b| ≤ 1) (h0 : 1 < |b|) (h1 : 1 < |b-w/2|) (h2 : 1 < |b-w|), (w_tent) w a + (w_tent) w c = 2*(w_tent) w b := by
  have linearTent := aux_linearTent N₀ k S p hk0 hkdef hs hp1
  intro w a b c hw he ha h0 h1 h2

  apply linearTent w a b c hw he
  rw [abs_le] at ha
  rw [lt_abs] at h0 h1 h2
  rcases h0 with l | l
  · rcases h1 with m | m
    · rcases h2 with r | r
      · right; right; right
        constructor <;> [linarith only [ha,r]; constructor <;> linarith only [ha,r,he]]
      · right; right; left
        repeat' first | constructor | linarith only [ha,m,r,he]
    · right; left
      repeat' first | constructor | linarith only [ha,l,m,he]
  · left
    repeat' first | constructor | linarith only [ha,l,he]
private theorem aux_nearCard :
  ∀ (a : ℝ), ((w_near) a).card ≤ 4 := by
  intro a

  unfold w_near
  rw [Nat.card_Icc]
  omega
private theorem aux_away :
  ∀ (a : ℝ) (n : ℕ) (hn : n ∉ (w_near) a), 1 < |(n:ℝ)-a| := by
  intro a n hn

  by_contra! hh
  rw [abs_le] at hh
  apply hn
  apply Finset.mem_Icc.mpr
  have hf : ⌊a⌋₊ ≤ n+1 := by
    apply Nat.floor_le_of_le
    push_cast
    linarith only [hh]
  have hf' : (n:ℝ) < ⌊a⌋₊ + (2:ℝ) := by linarith only [hh, Nat.lt_floor_add_one a]
  have hf'' : n < ⌊a⌋₊+2 := by exact_mod_cast hf'
  omega
private theorem aux_knotCard :
  ∀ (a w : ℝ), ((w_knots) a w).card ≤ 12 := by
  have nearCard := aux_nearCard N₀ k S p hk0 hkdef hs hp1
  intro a w

  refine (Finset.card_union_le _ _).trans ?_
  have h := Finset.card_union_le ((w_near) a) ((w_near) (a+w/2))
  have h0 := nearCard a
  have h1 := nearCard (a+w/2)
  have h2 := nearCard (a+w)
  omega
private theorem aux_knotFree :
  ∀ (a w : ℝ) (hw : 0 < w) (n : ℕ) (hn : n ∉ (w_knots) a w), (w_tent) w ((n:ℝ)+1-a) + (w_tent) w ((n:ℝ)-1-a) = 2*(w_tent) w ((n:ℝ)-a) := by
  have tentAway := aux_tentAway N₀ k S p hk0 hkdef hs hp1
  have away := aux_away N₀ k S p hk0 hkdef hs hp1
  intro a w hw n hn

  simp only [w_knots, Finset.mem_union, not_or] at hn
  apply tentAway w _ _ _ hw (by ring)
  · rw [show (n:ℝ)+1-a-(n-a) = 1 by ring, abs_one]
  · exact away a n hn.1.1
  · rw [sub_sub]
    exact away _ n hn.1.2
  · rw [sub_sub]
    exact away _ n hn.2
private theorem aux_pulseTV :
  ∀ (s j m l b e : ℕ), (∑ x ∈ Finset.Ico b e, |(w_dp k) s j m l (x+1)-(w_dp k) s j m l x|) ≤ 80/(2:ℝ)^(30*k) := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have hpulse := aux_hpulse N₀ k S p hk0 hkdef hs hp1
  have hcoeff := aux_hcoeff N₀ k S p hk0 hkdef hs hp1
  have knotCard := aux_knotCard N₀ k S p hk0 hkdef hs hp1
  have knotFree := aux_knotFree N₀ k S p hk0 hkdef hs hp1
  intro s j m l b e

  let a : ℝ := (w_coord k) j m l
  let w : ℝ := ((w_H k) j:ℝ)/8
  let u : ℝ := (s:ℝ)+a-w
  let v : ℝ := (s:ℝ)+(w_N k)-a-2*(w_H k) j
  let t : ℝ := (s:ℝ)+(w_N k)-a-4*(w_H k) j
  let T := insert s ((w_knots) u w ∪ (w_knots) v w ∪ (w_knots) t w)
  have hw : 0 < w := by unfold w; have := hH0 j; positivity
  have hc : T.card ≤ 40 := by
    have h := Finset.card_insert_le s ((w_knots) u w ∪ (w_knots) v w ∪ (w_knots) t w)
    have h1 := Finset.card_union_le ((w_knots) u w ∪ (w_knots) v w) ((w_knots) t w)
    have h2 := Finset.card_union_le ((w_knots) u w) ((w_knots) v w)
    have h3 := knotCard u w
    have h4 := knotCard v w
    have h5 := knotCard t w
    unfold T
    omega
  have sym (y : ℝ) : (w_tent) w (w-y) = (w_tent) w y := by
    unfold w_tent
    rw [show 2*(w-y)/w-1 = -(2*y/w-1) by field_simp; ring, abs_neg]
  have rep (x : ℕ) (hx : s ≤ x) : (w_pulse k) j m l (x-s) =
      (w_A k) j*((w_tent) w ((x:ℝ)-u)-(w_tent) w ((x:ℝ)-v)-4*(w_tent) w ((x:ℝ)-t)) := by
    change (w_A k) j * ((w_tent) w (a-((x-s:ℕ):ℝ)) - (w_tent) w (((x-s:ℕ):ℝ)-(w_N k)+a+2*(w_H k) j) -
      4*(w_tent) w (((x-s:ℕ):ℝ)-(w_N k)+a+4*(w_H k) j)) = _
    rw [Nat.cast_sub hx, show a-((x:ℝ)-s) = w-(x-u) by unfold u; ring, sym,
      show (x:ℝ)-s-(w_N k)+a+2*(w_H k) j = x-v by unfold v; ring,
      show (x:ℝ)-s-(w_N k)+a+4*(w_H k) j = x-t by unfold t; ring]
  have vanish (x : ℕ) (hx : x ∉ T) : (w_dp k) s j m l (x+1)-(w_dp k) s j m l x = 0 := by
    simp only [T, Finset.mem_insert, Finset.mem_union, not_or] at hx
    unfold w_dp
    rw [Nat.add_sub_cancel]
    rcases lt_or_gt_of_ne hx.1 with h | h
    · rw [show x+1-s = 0 by omega, show x-s = 0 by omega, show x-1-s = 0 by omega]
      ring
    · rw [rep (x+1) (by omega), rep x (by omega), rep (x-1) (by omega),
        Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
      have hu' := knotFree u w hw x hx.2.1.1
      have hv' := knotFree v w hw x hx.2.1.2
      have ht' := knotFree t w hw x hx.2.2
      linear_combination (w_A k) j * hu' - (w_A k) j * hv' - 4*(w_A k) j * ht'
  have bd (x : ℕ) : |(w_dp k) s j m l x| ≤ 1/(2:ℝ)^(30*k) := by
    have hle : x-1-s ≤ x-s := by omega
    have hdiff : |((x-s:ℕ):ℝ)-((x-1-s:ℕ):ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)), ← Nat.cast_sub hle]
      exact_mod_cast (show x-s-(x-1-s) ≤ 1 by omega)
    exact (hpulse j m l _ _).trans ((mul_le_of_le_one_right (by positivity) hdiff).trans (hcoeff j))
  let W := (Finset.Ico b e) ∩ T
  have eq : (∑ x ∈ W, |(w_dp k) s j m l (x+1)-(w_dp k) s j m l x|) =
      ∑ x ∈ Finset.Ico b e, |(w_dp k) s j m l (x+1)-(w_dp k) s j m l x| := by
    apply Finset.sum_subset (Finset.inter_subset_left)
    intro x hx hn
    rw [vanish x (fun h => hn (Finset.mem_inter.mpr ⟨hx,h⟩)), abs_zero]
  rw [← eq]
  calc
    _ ≤ ∑ _x ∈ W, 2/(2:ℝ)^(30*k) := by
      apply Finset.sum_le_sum
      intro x _
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (bd (x+1)) (bd x)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hw' : W.card ≤ 40 := (Finset.card_le_card Finset.inter_subset_right).trans hc
      have hw'' : (W.card:ℝ) ≤ 40 := by exact_mod_cast hw'
      linarith only [hw'']
private theorem aux_variation :
  ∀ (s b e : ℕ), (∑ x ∈ Finset.Ico b e, |(w_g k) s (x+1)-(w_g k) s x|) ≤ 80 := by
  have globalSum := aux_globalSum N₀ k S p hk0 hkdef hs hp1
  have pulseTV := aux_pulseTV N₀ k S p hk0 hkdef hs hp1
  intro s b e

  let f := fun j m l x => |(w_dp k) s j m l (x+1)-(w_dp k) s j m l x|
  have hbound (x : ℕ) : |(w_g k) s (x+1)-(w_g k) s x| ≤ ∑ j ∈ Finset.range k,
      ∑ m ∈ Finset.range (w_cells k), ∑ l ∈ Finset.range ((w_P k)/(32*(w_H k) j)), f j m l x := by
    simp only [w_g,w_G,w_group, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro m _
    exact Finset.abs_sum_le_sum_abs _ _
  refine (Finset.sum_le_sum (s := Finset.Ico b e) (fun x _ => hbound x)).trans ?_
  rw [Finset.sum_comm]
  have eq (j : ℕ) : (∑ x ∈ Finset.Ico b e, ∑ m ∈ Finset.range (w_cells k),
      ∑ l ∈ Finset.range ((w_P k)/(32*(w_H k) j)), f j m l x) = ∑ m ∈ Finset.range (w_cells k),
      ∑ l ∈ Finset.range ((w_P k)/(32*(w_H k) j)), ∑ x ∈ Finset.Ico b e, f j m l x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [Finset.sum_comm]
  simp only [eq]
  refine (le_abs_self _).trans ?_
  apply globalSum (fun j m l => ∑ x ∈ Finset.Ico b e, f j m l x) 80 (by norm_num)
  intro j m l
  rw [abs_of_nonneg (Finset.sum_nonneg (fun x _ => abs_nonneg _))]
  exact pulseTV s j m l b e
private theorem aux_localAP :
  let C : ℝ := 2^100
  ∀ (b e : ℕ) (hb : 1 ≤ b) (he : b ≤ e) (_ : e ≤ (w_N k)) (s : ℕ) (_ : s ∈ S), |(w_g k) s b| + |(w_g k) s e| + (∑ x ∈ Finset.Ico b e, |(w_g k) s (x+1)-(w_g k) s x|) ≤ C/2*(w_L k)^2 ∧
      |∑ x ∈ Finset.Icc b e, (w_g k) s x| ≤ C/2*(w_L k)^2 * Real.sqrt ((e+1-b:ℕ):ℝ) := by
  intro C
  have unit := aux_unit N₀ k S p hk0 hkdef hs hp1
  have hLmin := aux_hLmin N₀ k S p hk0 hkdef hs hp1
  have interval := aux_interval N₀ k S p hk0 hkdef hs hp1
  have variation := aux_variation N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro b e hb he _ s _

  refine ⟨?_, interval s b e hb he⟩
  have hg (x : ℕ) : |(w_g k) s x| ≤ 1 := by
    unfold w_g
    rw [show x-1-s = x-s-1 by omega]
    exact unit _
  have hL1 : 1 ≤ (w_L k) := (show (1:ℝ) ≤ k by exact_mod_cast hk).trans hLmin
  have hl2 : 1 ≤ (w_L k)^2 := one_le_pow₀ hL1
  unfold C
  linarith only [hl2, hg b, hg e, variation s b e]
private theorem aux_largeShift :
  ∀ (i : ℕ) (hi : (w_P k) ≤ 2^i) (hb : (w_B k S p) 0 = 0), |(w_U k S p) i| ≤ (w_L k)/4 := by
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have hLmax := aux_hLmax N₀ k S p hk0 hkdef hs hp1
  have oneGroup := aux_oneGroup N₀ k S p hk0 hkdef hs hp1
  have groupSize := aux_groupSize N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  have hp (s : ℕ) (h : s ∈ S) : 0 ≤ p s := (hs s h).2
  intro i hi hb

  let R := (2:ℝ)^(38*k)
  have hR : 0 < R := by unfold R; positivity
  have hsize' (x : ℕ) : |(w_G k) x| ≤ 6144*(w_L k)*R := by
    by_cases hx : (w_G k) x = 0
    · rw [hx, abs_zero]; positivity
    obtain ⟨j,hj',_,he⟩ := oneGroup x hx
    rw [he]
    refine (groupSize j x hj').trans ?_
    have hrt : Real.sqrt ((w_H k) j) ≤ R := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨hR.le, ?_⟩
      unfold R w_H
      rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    unfold w_A
    linarith only [mul_le_mul_of_nonneg_left hrt hLpos.le]
  have hf (x : ℕ) : |(w_F k S p) x| ≤ 6144*(w_L k)*R :=
    avgAbs S p (fun s => (w_G k) (x-s)) _ hp hp1 (fun s _ => hsize' _)
  have hpow : 4*6144^2*(w_L k)*R^2 ≤ (2:ℝ)^i := by
    have hx : 100*(k:ℝ) ≤ (2:ℝ)^(7+k) := by
      rw [pow_add]
      have hh : (k:ℝ) < (2:ℝ)^k := by exact_mod_cast (show k < 2^k from Nat.lt_two_pow_self)
      linarith
    have hi' : (2:ℝ)^(80*k) ≤ 2^i := by exact_mod_cast hi
    calc
      _ ≤ (2:ℝ)^28 * 2^(7+k) * R^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul (by norm_num) (hLmax.trans hx) hLpos.le (by positivity)
      _ ≤ (2:ℝ)^(80*k) := by
        unfold R
        rw [← pow_mul, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := hi'
  have ha : (6144*(w_L k)*R)^2 ≤ ((2^i:ℕ):ℝ)*((w_L k)/4) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right hpow hLpos.le]
  have hh := tail (w_F k S p) (w_N k) (2^i) _ (w_L k) (by omega) (by positivity) hf ha
  unfold w_U
  rw [hb, zero_sub, neg_div, abs_neg]
  simpa only [w_B, Nat.cast_pow, Nat.cast_ofNat] using hh
private theorem aux_groupSupport :
  ∀ (j s : ℕ) (hj' : j < k), ∃ T : Finset ℕ,
      k*T.card ≤ (w_N k) ∧ ∀ x : ℕ, (w_group k) j (x-s) ≠ 0 → x ∈ T := by
  have hP := aux_hP N₀ k S p hk0 hkdef hs hp1
  have hqP := aux_hqP N₀ k S p hk0 hkdef hs hp1
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hcoord := aux_hcoord N₀ k S p hk0 hkdef hs hp1
  have localize := aux_localize N₀ k S p hk0 hkdef hs hp1
  have onePulse := aux_onePulse N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j s hj'

  let W := fun m l => Finset.Icc ((w_coord k) j m l-(w_H k) j+s) ((w_coord k) j m l+4*(w_H k) j+s) ∪
    Finset.Icc ((w_N k)-((w_coord k) j m l+4*(w_H k) j)+s) ((w_N k)-((w_coord k) j m l-(w_H k) j)+s)
  let R := Finset.range ((w_P k)/(32*(w_H k) j))
  let T := (Finset.range (w_cells k)).biUnion fun m => R.biUnion (W m)
  have hw (m l : ℕ) : (W m l).card ≤ 32*(w_H k) j := by
    unfold W
    refine (Finset.card_union_le _ _).trans ?_
    rw [Nat.card_Icc, Nat.card_Icc]
    have hh := hH0 j
    omega
  have hm (m : ℕ) : (R.biUnion (W m)).card ≤ (w_P k) := by
    calc
      _ ≤ ∑ l ∈ R, (W m l).card := Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ R, 32*(w_H k) j := Finset.sum_le_sum (fun l _ => hw m l)
      _ ≤ (w_P k) := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        unfold R
        rw [Finset.card_range]
        exact Nat.mul_div_le _ _
  refine ⟨T,?_,?_⟩
  · have ht : T.card ≤ (w_cells k)*(w_P k) := by
      refine Finset.card_biUnion_le.trans ?_
      exact (Finset.sum_le_sum (s := Finset.range (w_cells k)) (fun m _ => hm m)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul])
    have hc := Nat.mul_div_le (w_N k) (16*(w_P k)*k)
    change 16*(w_P k)*k*(w_cells k) ≤ (w_N k) at hc
    refine (Nat.mul_le_mul_left k ht).trans ?_
    nlinarith only [hc,Nat.zero_le (k*(w_cells k)*(w_P k))]
  · intro x hx
    obtain ⟨m,l,hv,hn,_⟩ := onePulse j (x-s) hj' hx
    refine Finset.mem_biUnion.mpr ⟨m,Finset.mem_range.mpr hv.2.1,Finset.mem_biUnion.mpr
      ⟨l,Finset.mem_range.mpr hv.2.2,?_⟩⟩
    have ha := hcoord j m l hj' hv.2.1 hv.2.2
    have hh := hH0 j
    have hl := localize j m l (x-s) hv hn
    simp only [W, Finset.mem_union, Finset.mem_Icc]
    unfold w_loc at hl
    omega
private theorem aux_energySplit :
  ∀ (x y : ℕ), ((w_G k) x-(w_G k) y)^2 ≤
      2 * ∑ j ∈ Finset.range k, ((w_group k) j x-(w_group k) j y)^2 := by
  have unique := aux_unique N₀ k S p hk0 hkdef hs hp1
  have onePulse := aux_onePulse N₀ k S p hk0 hkdef hs hp1
  intro x y

  let Z := (Finset.range k).filter fun j => (w_group k) j x-(w_group k) j y ≠ 0
  have sing (u : ℕ) : ((Finset.range k).filter fun j => (w_group k) j u ≠ 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj'
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj',hj''⟩ := Finset.mem_filter.mp hj'
    obtain ⟨m,l,hv,hp',_⟩ := onePulse i u (Finset.mem_range.mp hi) hi'
    obtain ⟨m',l',hv',hp'',_⟩ := onePulse j u (Finset.mem_range.mp hj') hj''
    exact (unique i m l j m' l' u hv hv' hp' hp'').1
  have hc : Z.card ≤ 2 := by
    have sub : Z ⊆ ((Finset.range k).filter fun j => (w_group k) j x ≠ 0) ∪
        ((Finset.range k).filter fun j => (w_group k) j y ≠ 0) := by
      intro j hj'
      obtain ⟨hj',hne⟩ := Finset.mem_filter.mp hj'
      by_cases h : (w_group k) j x = 0
      · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hj',fun h' => hne (by rw [h,h',sub_zero])⟩))
      · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hj',h⟩))
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (sing x) (sing y)))
  have eq : (w_G k) x-(w_G k) y = ∑ j ∈ Z, ((w_group k) j x-(w_group k) j y) := by
    unfold w_G
    rw [← Finset.sum_sub_distrib]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj' hn
    exact not_ne_iff.mp (fun h => hn (Finset.mem_filter.mpr ⟨hj',h⟩))
  rw [eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Z (fun _ => (1:ℝ)) (fun j => (w_group k) j x-(w_group k) j y)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  refine hcs.trans ?_
  exact mul_le_mul (by exact_mod_cast hc)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
private theorem aux_groupPoint :
  ∀ (j x h s : ℕ) (hj' : j < k), ((w_group k) j (x-s)-(w_group k) j (x-h-s))^2 ≤ (2:ℝ)^36*(w_L k)^2*(w_cost k) h j := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have groupSize := aux_groupSize N₀ k S p hk0 hkdef hs hp1
  have groupLip := aux_groupLip N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j x h s hj'

  let u := x-s
  let v := x-h-s
  have hh : (0:ℝ) < (w_H k) j := by exact_mod_cast hH0 j
  have hdiff : |(u:ℝ)-v| ≤ (h:ℝ) := by
    have hle : v ≤ u := by unfold u v; omega
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)), ← Nat.cast_sub hle]
    exact Nat.cast_le.mpr (by unfold u v; omega)
  unfold w_cost
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (2:ℝ)^36*(w_L k)^2)]
  apply le_min
  · have hab : |(w_group k) j u-(w_group k) j v| ≤ (2:ℝ)^18*(w_L k)*Real.sqrt ((w_H k) j) := by
      refine (abs_sub _ _).trans ((add_le_add (groupSize j u hj') (groupSize j v hj')).trans ?_)
      unfold w_A
      linarith only [mul_nonneg hLpos.le (Real.sqrt_nonneg ((w_H k) j))]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hh.le, mul_pow, ← pow_mul] at hsq
    exact hsq
  · have hab : |(w_group k) j u-(w_group k) j v| ≤ (2:ℝ)^18*(w_L k)*h/Real.sqrt ((w_H k) j) := by
      refine (groupLip j u v hj').trans ?_
      rw [div_mul_eq_mul_div, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hdiff hLpos.le, mul_nonneg hLpos.le (Nat.cast_nonneg h)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs, div_pow, Real.sq_sqrt hh.le, mul_pow, mul_pow, ← pow_mul, mul_div_assoc] at hsq
    exact hsq
private theorem aux_energyRaw :
  ∀ (M h s : ℕ), (∑ x ∈ Finset.Ico 1 M, ((w_G k) (x-s)-(w_G k) (x-h-s))^2) ≤
        2*(2*(w_N k)/(k:ℝ)*((2:ℝ)^36*(w_L k)^2)) * ∑ j ∈ Finset.range k, (w_cost k) h j := by
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have groupSupport := aux_groupSupport N₀ k S p hk0 hkdef hs hp1
  have energySplit := aux_energySplit N₀ k S p hk0 hkdef hs hp1
  have groupPoint := aux_groupPoint N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro M h s

  refine (Finset.sum_le_sum (s := Finset.Ico 1 M) (fun x _ => energySplit (x-s) (x-h-s))).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc 2, Finset.mul_sum (Finset.range k) (fun j => (w_cost k) h j)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro j hj'
  have hjk := Finset.mem_range.mp hj'
  obtain ⟨T,hT,ht⟩ := groupSupport j s hjk
  obtain ⟨V,hV,hv⟩ := groupSupport j (h+s) hjk
  let W := Finset.Ico 1 M ∩ (T ∪ V)
  have hc : (W.card:ℝ) ≤ 2*(w_N k)/(k:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0:ℝ)<k)).mpr
    have hw : W.card ≤ T.card + V.card := (Finset.card_le_card Finset.inter_subset_right).trans
      (Finset.card_union_le _ _)
    have h' := Nat.mul_le_mul_left k hw
    rw [Nat.mul_add] at h'
    exact_mod_cast (show W.card*k ≤ 2*(w_N k) by rw [Nat.mul_comm]; omega)
  have eq : (∑ x ∈ W, ((w_group k) j (x-s)-(w_group k) j (x-h-s))^2) =
      ∑ x ∈ Finset.Ico 1 M, ((w_group k) j (x-s)-(w_group k) j (x-h-s))^2 := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro x hx hn
    have h1 : (w_group k) j (x-s) = 0 := by
      by_contra h'
      exact hn (Finset.mem_inter.mpr ⟨hx, Finset.mem_union.mpr (.inl (ht x h'))⟩)
    have h2 : (w_group k) j (x-(h+s)) = 0 := by
      by_contra h'
      exact hn (Finset.mem_inter.mpr ⟨hx, Finset.mem_union.mpr (.inr (hv x h'))⟩)
    rw [h1, Nat.sub_sub, h2, sub_zero, zero_pow (by norm_num)]
  rw [← eq]
  refine (Finset.sum_le_sum (fun x _ => groupPoint j x h s hjk)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc (2*(w_N k)/(k:ℝ))]
  apply mul_le_mul_of_nonneg_right hc
  unfold w_cost
  positivity
private theorem aux_sumCost :
  ∀ (h : ℕ), (∑ j ∈ Finset.range k, (w_cost k) h j) ≤ 4*(h:ℝ) := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro h

  let v := fun j => min (h:ℝ) ((h:ℝ)^2/(w_H k) j)
  let u := fun j => min (((w_H k) j:ℝ)/16) (h:ℝ)
  have cheap (j : ℕ) : (w_cost k) h j ≤ 2*((u (j+1)-u j) + (v j-v (j+1))) := by
    have hh : (0:ℝ) < (w_H k) j := by exact_mod_cast hH0 j
    have hn : ((w_H k) (j+1):ℝ) = 16*((w_H k) j:ℝ) := by
      unfold w_H
      rw [show 72*k+4*(j+1) = 72*k+4*j+4 by omega, pow_add]
      push_cast
      ring
    unfold w_cost u v
    rw [hn, show 16*((w_H k) j:ℝ)/16 = (w_H k) j by ring,
      show (h:ℝ)^2/(16*(w_H k) j) = ((h:ℝ)^2/(w_H k) j)/16 by ring]
    have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
    rcases le_total ((w_H k) j:ℝ) (h:ℝ) with hle | hle
    · have he : (h:ℝ) ≤ (h:ℝ)^2/(w_H k) j := (le_div_iff₀ hh).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hle h0])
      rw [min_eq_left hle, min_eq_left (show ((w_H k) j:ℝ)/16 ≤ h by linarith), min_eq_left he]
      linarith only [hh, min_le_left ((w_H k) j:ℝ) ((h:ℝ)^2/(w_H k) j), min_le_left (h:ℝ) (((h:ℝ)^2/(w_H k) j)/16)]
    · have he : (h:ℝ)^2/(w_H k) j ≤ h := (div_le_iff₀ hh).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hle h0])
      have hp' : 0 ≤ (h:ℝ)^2/(w_H k) j := by positivity
      rw [min_eq_right hle, min_eq_right he]
      linarith only [hp', min_le_right ((w_H k) j:ℝ) ((h:ℝ)^2/(w_H k) j), min_le_right (h:ℝ) (((h:ℝ)^2/(w_H k) j)/16),
        min_le_right (((w_H k) j:ℝ)/16) (h:ℝ)]
  refine (Finset.sum_le_sum (s := Finset.range k) (fun j _ => cheap j)).trans ?_
  simp only [← Finset.mul_sum, show ∀ j, v j-v (j+1) = -(v (j+1)-v j) by intro j; ring,
    Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_range_sub]
  have hu0 : 0 ≤ u 0 := by unfold u; positivity
  have hvk : 0 ≤ v k := by unfold v; positivity
  have huk : u k ≤ h := min_le_right _ _
  have hv0 : v 0 ≤ h := min_le_left _ _
  linarith only [hu0,hvk,huk,hv0]
private theorem aux_energy :
  let C : ℝ := 2^100
  ∀ (M h : ℕ) (hm : 16 ≤ M) (hh : 1 ≤ h) (hhm : h ≤ M) (s : ℕ) (_ : s ∈ S), (∑ x ∈ Finset.Ico 1 M, ((w_G k) (x-s)-(w_G k) (x-h-s))^2) ≤
        C * min (Real.log M) ((Real.log (2*(M:ℝ)/h))^2) * ((M:ℝ)*h) := by
  intro C
  have outside := aux_outside N₀ k S p hk0 hkdef hs hp1
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have hLmax := aux_hLmax N₀ k S p hk0 hkdef hs hp1
  have energyRaw := aux_energyRaw N₀ k S p hk0 hkdef hs hp1
  have sumCost := aux_sumCost N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro M h hm hh hhm s _

  let R := min (Real.log M) ((Real.log (2*(M:ℝ)/h))^2)
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0R : (0:ℝ) < k := by linarith only [hkR]
  have hhR : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hmR : (16:ℝ) ≤ M := by exact_mod_cast hm
  have log2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h'
    linarith only [h']
  have hr : 1/4 ≤ R := by
    have hlm := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith only [hmR] : (2:ℝ) ≤ M)
    have hratio : (2:ℝ) ≤ 2*M/h := by
      apply (le_div_iff₀ hhR).mpr
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hhm) (by norm_num)
    have hlr := Real.log_le_log (by norm_num : (0:ℝ)<2) hratio
    apply le_min
    · linarith only [hlm,log2]
    · nlinarith only [hlr,log2,sq_nonneg (Real.log (2*(M:ℝ)/h)-1/2)]
  by_cases hsmall : 5*M ≤ (w_N k)
  · have hz : (∑ x ∈ Finset.Ico 1 M, ((w_G k) (x-s)-(w_G k) (x-h-s))^2) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hlt := (Finset.mem_Ico.mp hx).2
      rw [outside (x-s) (.inl (by omega)), outside (x-h-s) (.inl (by omega))]
      norm_num
    rw [hz]
    change 0 ≤ C*R*((M:ℝ)*h)
    have hr0 : 0 ≤ R := by linarith only [hr]
    unfold C
    positivity
  have hNM : ((w_N k):ℝ) ≤ 5*M := by exact_mod_cast (show (w_N k) ≤ 5*M by omega)
  have bound : (w_L k)^2*(∑ j ∈ Finset.range k, (w_cost k) h j) ≤ 40000*(k:ℝ)*R*h := by
    by_cases hshort : h ≤ 2^(90*k)
    · have hm' : 2^(9*k) * h ≤ M := by
        have h1 : 5*(2^(9*k)*h) ≤ (w_N k) := by
          calc
            _ ≤ 2^k*(2^(9*k)*2^(90*k)) := Nat.mul_le_mul (by have : k < 2^k := Nat.lt_two_pow_self; omega) (Nat.mul_le_mul_left _ hshort)
            _ = (w_N k) := by unfold w_N; rw [← pow_add, ← pow_add, show k+(9*k+90*k) = 100*k by omega]
        omega
      have hmr : (2:ℝ)^(9*k) ≤ M := by
        exact_mod_cast (show 2^(9*k) ≤ M from (Nat.le_mul_of_pos_right _ hh).trans hm')
      have hhr : (2:ℝ)^(9*k) ≤ 2*M/h := by
        apply (le_div_iff₀ hhR).mpr
        have h' : (2:ℝ)^(9*k)*h ≤ M := by exact_mod_cast hm'
        linarith only [h',hmR]
      have low : (k:ℝ) ≤ Real.log ((2:ℝ)^(9*k)) := by
        rw [Real.log_pow]
        push_cast
        linarith only [mul_le_mul_of_nonneg_left log2 hk0R.le,hkR]
      have hkr : (k:ℝ) ≤ R := by
        apply le_min
        · exact low.trans (Real.log_le_log (by positivity) hmr)
        · have h' := low.trans (Real.log_le_log (by positivity) hhr)
          exact h'.trans (le_self_pow₀ (hkR.trans h') (by norm_num))
      refine (mul_le_mul_of_nonneg_left (sumCost h) (sq_nonneg (w_L k))).trans ?_
      have h1 := pow_le_pow_left₀ hLpos.le hLmax 2
      have h2 := mul_le_mul_of_nonneg_left hkr hk0R.le
      linarith only [mul_le_mul_of_nonneg_right h1 hhR.le,mul_le_mul_of_nonneg_right h2 hhR.le]
    · have hcap (j : ℕ) (hj' : j ∈ Finset.range k) : (w_L k)^2*(w_cost k) h j ≤ h := by
        have hjk := Finset.mem_range.mp hj'
        have hl : (w_L k) ≤ (2:ℝ)^(7+k) := by
          rw [pow_add]
          have h' : (k:ℝ) < (2:ℝ)^k := by exact_mod_cast (show k < 2^k from Nat.lt_two_pow_self)
          linarith only [h',hLmax,hkR]
        calc
          _ ≤ ((2:ℝ)^(7+k))^2 * (w_H k) j := by
            exact mul_le_mul (pow_le_pow_left₀ hLpos.le hl 2) (min_le_left _ _) (by unfold w_cost; positivity) (by positivity)
          _ ≤ (2:ℝ)^(90*k) := by
            unfold w_H
            rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ h := by exact_mod_cast (show 2^(90*k) ≤ h by omega)
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum hcap).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hhR.le
      linarith only [mul_le_mul_of_nonneg_left hr hk0R.le,hkR]
  refine (energyRaw M h s).trans ?_
  change _ ≤ C*R*((M:ℝ)*h)
  have hr0 : 0 ≤ R := by linarith only [hr]
  calc
    _ = (2:ℝ)^38*(w_N k)/k*((w_L k)^2*(∑ j ∈ Finset.range k, (w_cost k) h j)) := by ring
    _ ≤ (2:ℝ)^38*(w_N k)/k*(40000*k*R*h) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = (2:ℝ)^38*40000*(w_N k)*R*h := by field_simp
    _ ≤ C*R*((M:ℝ)*h) := by
      unfold C
      linarith only [mul_le_mul_of_nonneg_right hNM (mul_nonneg hr0 hhR.le),
        mul_nonneg (Nat.cast_nonneg M) (mul_nonneg hr0 hhR.le)]
private theorem aux_classify :
  ∀ (d j : ℕ) (hd : (w_dyad) d), d < (w_H k) j ∨ d = (w_H k) j ∨ d = 2*(w_H k) j ∨ d = 4*(w_H k) j ∨
      ∃ m : ℕ, d = 8*m*(w_H k) j := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  intro d j hd

  rcases hd with h | ⟨i,rfl⟩
  · left; rw [h]; exact hH0 j
  let a := 72*k+4*j
  by_cases h : i < a
  · left; exact Nat.pow_lt_pow_right (by norm_num) h
  have factor : (2:ℕ)^i = 2^(i-a)*w_H k j := by
    change (2:ℕ)^i = 2^(i-a)*2^a
    rw [← pow_add, Nat.sub_add_cancel (by omega : a ≤ i)]
  rw [factor]
  generalize i-a = u
  match u with
  | 0 => exact Or.inr (.inl (by simp))
  | 1 => exact Or.inr (.inr (.inl (by simp)))
  | 2 => exact Or.inr (.inr (.inr (.inl (by norm_num))))
  | v+3 =>
    refine Or.inr (.inr (.inr (.inr ⟨2^v,?_⟩)))
    rw [pow_add, Nat.mul_comm (2^v) (2^3)]
    rfl
private theorem aux_leftBounds :
  ∀ (j m l x : ℕ) (hne : (w_ltArm k) j m l x ≠ 0), x < (w_coord k) j m l ∧ 8*(w_coord k) j m l < 8*x + (w_H k) j := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have tentZero := aux_tentZero N₀ k S p hk0 hkdef hs hp1
  intro j m l x hne

  have hh : (0:ℝ) < (w_H k) j := by exact_mod_cast hH0 j
  have hw : 0 < ((w_H k) j:ℝ)/8 := by positivity
  have h1 : 0 < ((w_coord k) j m l:ℝ)-x := lt_of_not_ge (fun h => hne (tentZero _ _ hw (.inl h)))
  have h2 : ((w_coord k) j m l:ℝ)-x < ((w_H k) j:ℝ)/8 := lt_of_not_ge (fun h => hne (tentZero _ _ hw (.inr h)))
  constructor
  · exact_mod_cast (show (x:ℝ) < (w_coord k) j m l by linarith only [h1])
  · exact_mod_cast (show 8*((w_coord k) j m l:ℝ) < 8*x+(w_H k) j by linarith only [h2])
private theorem aux_rightBounds :
  ∀ (j m l b x : ℕ) (hne : (w_rtArm k) j m l b x ≠ 0), (w_N k) < x+(w_coord k) j m l+b*(w_H k) j ∧ 8*(x+(w_coord k) j m l+b*(w_H k) j) < 8*(w_N k)+(w_H k) j := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have tentZero := aux_tentZero N₀ k S p hk0 hkdef hs hp1
  intro j m l b x hne

  have hh : (0:ℝ) < (w_H k) j := by exact_mod_cast hH0 j
  have hw : 0 < ((w_H k) j:ℝ)/8 := by positivity
  let z := (x:ℝ)-(w_N k)+(w_coord k) j m l+b*(w_H k) j
  have h1 : 0 < z := lt_of_not_ge (fun h => hne (tentZero _ _ hw (.inl h)))
  have h2 : z < ((w_H k) j:ℝ)/8 := lt_of_not_ge (fun h => hne (tentZero _ _ hw (.inr h)))
  unfold z at h1 h2
  constructor
  · exact_mod_cast (show ((w_N k):ℝ) < x+((w_coord k) j m l:ℝ)+b*(w_H k) j by linarith only [h1])
  · exact_mod_cast (show 8*((x:ℝ)+(w_coord k) j m l+b*(w_H k) j) < 8*(w_N k)+(w_H k) j by linarith only [h2])
private theorem aux_matchArms :
  ∀ (j m l i n r b x y d s t : ℕ)
      (hv : (w_valid k) j m l) (hv' : (w_valid k) i n r) (hb : b = 2 ∨ b = 4)
      (hx : (w_ltArm k) j m l x ≠ 0) (hy : (w_rtArm k) i n r b y ≠ 0)
      (hs' : s ≤ (w_Q k)^2) (ht' : t ≤ (w_Q k)^2) (hd : (w_dyad) d) (hd' : 2*d ≤ (w_P k))
      (he : x+y+d+s+t = (w_N k)), j = i ∧ m = n ∧ l = r ∧ d = b*(w_H k) j := by
  have hP := aux_hP N₀ k S p hk0 hkdef hs hp1
  have hqP := aux_hqP N₀ k S p hk0 hkdef hs hp1
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hHP := aux_hHP N₀ k S p hk0 hkdef hs hp1
  have hQH := aux_hQH N₀ k S p hk0 hkdef hs hp1
  have inCell := aux_inCell N₀ k S p hk0 hkdef hs hp1
  have sameCell := aux_sameCell N₀ k S p hk0 hkdef hs hp1
  have classify := aux_classify N₀ k S p hk0 hkdef hs hp1
  have leftBounds := aux_leftBounds N₀ k S p hk0 hkdef hs hp1
  have rightBounds := aux_rightBounds N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j m l i n r b x y d s t hv hv' hb hx hy hs' ht' hd hd' he

  have h1 := leftBounds _ _ _ _ hx
  have h2 := rightBounds _ _ _ _ _ hy
  have hx' : (w_loc k) j m l x := by unfold w_loc; omega
  have hy' : (w_loc k) i n r ((w_N k)-y) := by unfold w_loc; rcases hb with rfl | rfl <;> omega
  have hxC := inCell j m l x hv hx'
  have hyC := inCell i n r ((w_N k)-y) hv' hy'
  have hsQ := hQH j
  have hsp := hHP j hv.1
  have hc : j*(w_cells k)+m = i*(w_cells k)+n := by
    unfold w_base at hxC hyC
    rcases lt_trichotomy (j*(w_cells k)+m) (i*(w_cells k)+n) with h | h | h
    · have hu := Nat.mul_le_mul_right (w_P k) (show j*(w_cells k)+m+1 ≤ i*(w_cells k)+n from h)
      rw [Nat.add_mul, one_mul] at hu
      omega
    · exact h
    · have hu := Nat.mul_le_mul_right (w_P k) (show i*(w_cells k)+n+1 ≤ j*(w_cells k)+m from h)
      rw [Nat.add_mul, one_mul] at hu
      omega
  have hbase : (w_base k) j m = (w_base k) i n := by unfold w_base; rw [hc]
  have hclose : 2*x ≤ 2*((w_N k)-y)+(w_P k) ∧ 2*((w_N k)-y) ≤ 2*x+(w_P k) := by omega
  obtain ⟨rfl,rfl⟩ := sameCell j m i n x ((w_N k)-y) hv.2.1 hv'.2.1 hxC hyC hclose
  have herr : |(d:ℤ)-(8*((r:ℤ)-l)+(b:ℤ))*((w_H k) j:ℤ)| < ((w_H k) j:ℤ) := by
    rw [show (8*((r:ℤ)-l)+(b:ℤ))*((w_H k) j:ℤ) = ((8*(w_H k) j*r:ℕ):ℤ) - ((8*(w_H k) j*l:ℕ):ℤ) + ((b*(w_H k) j:ℕ):ℤ) by push_cast; ring]
    unfold w_coord at h1 h2
    rw [abs_lt]
    omega
  obtain ⟨hl,hdn⟩ := resonance ((w_H k) j) d b l r (hH0 j) (by exact_mod_cast hb) (classify d j hd) herr
  exact ⟨rfl,rfl,hl,by exact_mod_cast hdn⟩
private theorem aux_decomp :
  ∀ (x : ℕ), (w_G k) x = (w_X k) x-(w_Y k) x := by
  intro x

  unfold w_G w_X w_Y w_total w_group
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  refine Finset.sum_congr rfl ?_
  intro m _
  refine Finset.sum_congr rfl ?_
  intro l _
  simp only [w_pulse,w_left,w_right,w_ltArm,w_rtArm,Nat.cast_ofNat]
  ring
private theorem aux_zeroTotal :
  ∀ (f : ℕ → ℕ → ℕ → ℝ) (hf : ∀ j m l, (w_valid k) j m l → f j m l = 0), (w_total k) f = 0 := by
  intro f hf

  apply Finset.sum_eq_zero
  intro j hj'
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro l hl
  exact hf j m l ⟨Finset.mem_range.mp hj',Finset.mem_range.mp hm,Finset.mem_range.mp hl⟩
private theorem aux_nonzeroTotal :
  ∀ (f : ℕ → ℕ → ℕ → ℝ) (hf : (w_total k) f ≠ 0), ∃ j m l, (w_valid k) j m l ∧ f j m l ≠ 0 := by
  have zeroTotal := aux_zeroTotal N₀ k S p hk0 hkdef hs hp1
  intro f hf

  by_contra! hn
  exact hf (zeroTotal f hn)
private theorem aux_leftRange :
  ∀ (x : ℕ) (hx : (w_X k) x ≠ 0), (w_N k)/4 ≤ x ∧ 16*x ≤ 5*(w_N k) := by
  have hP := aux_hP N₀ k S p hk0 hkdef hs hp1
  have hqP := aux_hqP N₀ k S p hk0 hkdef hs hp1
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have hcoord := aux_hcoord N₀ k S p hk0 hkdef hs hp1
  have leftBounds := aux_leftBounds N₀ k S p hk0 hkdef hs hp1
  have nonzeroTotal := aux_nonzeroTotal N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro x hx

  obtain ⟨j,m,l,hv,hne⟩ := nonzeroTotal _ hx
  have h := leftBounds j m l x (fun he => hne (by simp [w_left,he]))
  have ha := hcoord j m l hv.1 hv.2.1 hv.2.2
  omega
private theorem aux_rightRange :
  ∀ (x : ℕ) (hx : (w_Y k) x ≠ 0), 11*(w_N k) ≤ 16*x ∧ x + (w_N k)/4 ≤ (w_N k) := by
  have hP := aux_hP N₀ k S p hk0 hkdef hs hp1
  have hqP := aux_hqP N₀ k S p hk0 hkdef hs hp1
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have hcoord := aux_hcoord N₀ k S p hk0 hkdef hs hp1
  have rightBounds := aux_rightBounds N₀ k S p hk0 hkdef hs hp1
  have nonzeroTotal := aux_nonzeroTotal N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro x hx

  obtain ⟨j,m,l,hv,hne⟩ := nonzeroTotal _ hx
  have ha := hcoord j m l hv.1 hv.2.1 hv.2.2
  by_cases h2 : (w_rtArm k) j m l 2 x = 0
  · have h := rightBounds j m l 4 x (fun he => hne (by simp [w_right,h2,he]))
    omega
  · have h := rightBounds j m l 2 x h2
    omega
private theorem aux_combine :
  ∀ (d s t x : ℕ) (hs' : s ≤ (w_Q k)^2) (ht' : t ≤ (w_Q k)^2) (hd : 2*d ≤ (w_P k)), (w_G k) (x-s)*(w_G k) ((w_N k)-x-d-t) = -((w_X k) (x-s)*(w_Y k) ((w_N k)-x-d-t)) - (w_X k) ((w_N k)-x-d-t)*(w_Y k) (x-s) := by
  have hP := aux_hP N₀ k S p hk0 hkdef hs hp1
  have hqP := aux_hqP N₀ k S p hk0 hkdef hs hp1
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have decomp := aux_decomp N₀ k S p hk0 hkdef hs hp1
  have leftRange := aux_leftRange N₀ k S p hk0 hkdef hs hp1
  have rightRange := aux_rightRange N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro d s t x hs' ht' hd

  have hh : (w_X k) (x-s)*(w_X k) ((w_N k)-x-d-t) = 0 := by
    by_cases h : (w_X k) (x-s) = 0
    · rw [h,zero_mul]
    have h1 := leftRange _ h
    have h2 : (w_X k) ((w_N k)-x-d-t) = 0 := by
      by_contra hn
      have := leftRange _ hn
      omega
    rw [h2,mul_zero]
  have hh' : (w_Y k) (x-s)*(w_Y k) ((w_N k)-x-d-t) = 0 := by
    by_cases h : (w_Y k) (x-s) = 0
    · rw [h,zero_mul]
    have h1 := rightRange _ h
    have h2 : (w_Y k) ((w_N k)-x-d-t) = 0 := by
      by_contra hn
      have := rightRange _ hn
      omega
    rw [h2,mul_zero]
  rw [decomp,decomp]
  linear_combination hh + hh'
private theorem aux_reverseCross :
  ∀ (d s t : ℕ), (∑ x ∈ Finset.Ico 1 (w_N k), (w_X k) ((w_N k)-x-d-t)*(w_Y k) (x-s)) = (w_cross k) d t s := by
  have hP := aux_hP N₀ k S p hk0 hkdef hs hp1
  have hqP := aux_hqP N₀ k S p hk0 hkdef hs hp1
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have leftRange := aux_leftRange N₀ k S p hk0 hkdef hs hp1
  have rightRange := aux_rightRange N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro d s t

  let Z := Finset.Ico 1 ((w_N k)-d)
  have reduce (f g' : ℕ → ℝ) (hf : f 0 = 0) :
      (∑ x ∈ Finset.Ico 1 (w_N k), f ((w_N k)-x-d)*g' x) = ∑ x ∈ Z, f ((w_N k)-x-d)*g' x := by
    symm
    apply Finset.sum_subset
    · intro x hx
      simp only [Z,Finset.mem_Ico] at hx ⊢
      omega
    · intro x hx hn
      simp only [Z,Finset.mem_Ico] at hx hn
      rw [show (w_N k)-x-d = 0 by omega,hf,zero_mul]
  have hX : (w_X k) 0 = 0 := by by_contra hn; have := leftRange _ hn; omega
  have hY : (w_Y k) 0 = 0 := by by_contra hn; have := rightRange _ hn; omega
  have h1 := reduce (fun z => (w_X k) (z-t)) (fun z => (w_Y k) (z-s)) (by simpa using hX)
  have h2 := reduce (fun z => (w_Y k) (z-s)) (fun z => (w_X k) (z-t)) (by simpa using hY)
  unfold w_cross
  have swap (x : ℕ) : (w_X k) (x-t)*(w_Y k) ((w_N k)-x-d-s) = (w_Y k) ((w_N k)-x-d-s)*(w_X k) (x-t) := mul_comm _ _
  simp only [swap]
  rw [h1,h2]
  refine Finset.sum_bij (fun x _ => (w_N k)-x-d) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Z,Finset.mem_Ico] at hx ⊢
    omega
  · intro x hx y hy he
    simp only [Z,Finset.mem_Ico] at hx hy
    omega
  · intro x hx
    simp only [Z,Finset.mem_Ico] at hx
    refine ⟨(w_N k)-x-d,?_,by omega⟩
    simp only [Z,Finset.mem_Ico]
    omega
  · intro x hx
    simp only [Z,Finset.mem_Ico] at hx
    rw [show (w_N k)-((w_N k)-x-d)-d = x by omega,mul_comm]
private theorem aux_averageB :
  ∀ (d : ℕ) (hd : 2*d ≤ (w_P k)), (w_B k S p) d = ∑ s ∈ S, p s * ∑ t ∈ S, p t *
      (-(w_cross k) d s t - (w_cross k) d t s) := by
  have combine := aux_combine N₀ k S p hk0 hkdef hs hp1
  have reverseCross := aux_reverseCross N₀ k S p hk0 hkdef hs hp1
  intro d hd

  have pair (s t : ℕ) (hs' : s ∈ S) (ht' : t ∈ S) :
      (∑ x ∈ Finset.Ico 1 (w_N k), (w_G k) (x-s)*(w_G k) ((w_N k)-x-d-t)) = -(w_cross k) d s t - (w_cross k) d t s := by
    have hc (x : ℕ) := combine d s t x (hs s hs').1 (hs t ht').1 hd
    simp only [hc, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rw [reverseCross]
    rfl
  unfold w_B w_F
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro s hs'
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro t ht'
  rw [← pair s t hs' ht']
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  ring
private theorem aux_collapse :
  ∀ (j m l d s t x : ℕ) (hv : (w_valid k) j m l) (hs' : s ≤ (w_Q k)^2) (ht' : t ≤ (w_Q k)^2)
      (hd : (w_dyad) d) (hd' : 2*d ≤ (w_P k)), (w_left k) j m l (x-s)*(w_Y k) ((w_N k)-x-d-t) =
        (if d=2*(w_H k) j then (w_kernel k) j m l s t x else 0) +
        (if d=4*(w_H k) j then 4*(w_kernel k) j m l s t x else 0) := by
  have hP := aux_hP N₀ k S p hk0 hkdef hs hp1
  have hqP := aux_hqP N₀ k S p hk0 hkdef hs hp1
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have hcoord := aux_hcoord N₀ k S p hk0 hkdef hs hp1
  have leftBounds := aux_leftBounds N₀ k S p hk0 hkdef hs hp1
  have matchArms := aux_matchArms N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j m l d s t x hv hs' ht' hd hd'

  by_cases hx : (w_ltArm k) j m l (x-s) = 0
  · simp [w_left,w_kernel,hx]
  have hl := leftBounds _ _ _ _ hx
  have ha := hcoord j m l hv.1 hv.2.1 hv.2.2
  have hxs : s ≤ x := by omega
  have hxt : x+d+t ≤ (w_N k) := by omega
  let y := (w_N k)-x-d-t
  have he : x-s+y+d+s+t = (w_N k) := by unfold y; omega
  have match' (i n r b : ℕ) (hv' : (w_valid k) i n r) (hb : b = 2 ∨ b = 4)
      (hy : (w_rtArm k) i n r b y ≠ 0) : j = i ∧ m = n ∧ l = r ∧ d = b*(w_H k) j :=
    matchArms j m l i n r b (x-s) y d s t hv hv' hb hx hy hs' ht' hd hd' he
  have vanish (i n r : ℕ) (hv' : (w_valid k) i n r) (hn : ¬(j=i ∧ m=n ∧ l=r)) : (w_right k) i n r y = 0 := by
    have hz (b : ℕ) (hb : b = 2 ∨ b = 4) : (w_rtArm k) i n r b y = 0 := by
      by_contra hy
      obtain ⟨h1,h2,h3,_⟩ := match' i n r b hv' hb hy
      exact hn ⟨h1,h2,h3⟩
    simp [w_right,hz 2 (.inl rfl),hz 4 (.inr rfl)]
  have hy : (w_Y k) y = (w_right k) j m l y := by
    unfold w_Y w_total
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hv.1)]
    · rw [Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr hv.2.1)]
      · apply Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr hv.2.2)
        intro r hr hne
        exact vanish j m r ⟨hv.1,hv.2.1,Finset.mem_range.mp hr⟩ (fun h => hne h.2.2.symm)
      · intro n hn hne
        apply Finset.sum_eq_zero
        intro r hr
        exact vanish j n r ⟨hv.1,Finset.mem_range.mp hn,Finset.mem_range.mp hr⟩ (fun h => hne h.2.1.symm)
    · intro i hi hne
      apply Finset.sum_eq_zero
      intro n hn
      apply Finset.sum_eq_zero
      intro r hr
      exact vanish i n r ⟨Finset.mem_range.mp hi,Finset.mem_range.mp hn,Finset.mem_range.mp hr⟩ (fun h => hne h.1.symm)
  have formula (b : ℕ) (hb : b = 2 ∨ b = 4) : (w_rtArm k) j m l b y =
      if d=b*(w_H k) j then (w_tent) (((w_H k) j:ℝ)/8) (((w_coord k) j m l:ℝ)-x-t) else 0 := by
    split
    · rename_i hd''
      have he' : (y:ℝ)+x+b*(w_H k) j+t = (w_N k) := by
        exact_mod_cast (show y+x+b*(w_H k) j+t=(w_N k) by omega)
      unfold w_rtArm
      rw [show (y:ℝ)-(w_N k)+(w_coord k) j m l+b*(w_H k) j = ((w_coord k) j m l:ℝ)-x-t by linarith only [he']]
    · rename_i hn
      by_contra hne
      exact hn (match' j m l b hv hb hne).2.2.2
  change (w_left k) j m l (x-s)*(w_Y k) y = _
  rw [hy]
  unfold w_left w_right w_kernel
  rw [formula 2 (.inl rfl), formula 4 (.inr rfl)]
  split_ifs <;> ring
private theorem aux_crossEq :
  ∀ (d s t : ℕ) (hs' : s ≤ (w_Q k)^2) (ht' : t ≤ (w_Q k)^2) (hd : (w_dyad) d) (hd' : 2*d ≤ (w_P k)), (w_cross k) d s t = ∑ j ∈ Finset.range k, ((if d=2*(w_H k) j then (w_mass k) j s t else 0) +
        (if d=4*(w_H k) j then 4*(w_mass k) j s t else 0)) := by
  have collapse := aux_collapse N₀ k S p hk0 hkdef hs hp1
  intro d s t hs' ht' hd hd'

  unfold w_cross w_X w_total
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j hj'
  have aux (m l : ℕ) (hm : m < (w_cells k)) (hl : l < (w_P k)/(32*(w_H k) j)) :
      (∑ x ∈ Finset.Ico 1 (w_N k), (w_left k) j m l (x-s)*(w_Y k) ((w_N k)-x-d-t)) =
      ∑ x ∈ Finset.Ico 1 (w_N k), ((if d=2*(w_H k) j then (w_kernel k) j m l s t x else 0) +
        (if d=4*(w_H k) j then 4*(w_kernel k) j m l s t x else 0)) := by
    refine Finset.sum_congr rfl ?_
    intro x _
    exact collapse j m l d s t x ⟨Finset.mem_range.mp hj',hm,hl⟩ hs' ht' hd hd'
  rw [Finset.sum_comm]
  have swap (m : ℕ) (hm : m ∈ Finset.range (w_cells k)) :
      (∑ x ∈ Finset.Ico 1 (w_N k), ∑ l ∈ Finset.range ((w_P k)/(32*(w_H k) j)), (w_left k) j m l (x-s)*(w_Y k) ((w_N k)-x-d-t)) =
      ∑ l ∈ Finset.range ((w_P k)/(32*(w_H k) j)), ∑ x ∈ Finset.Ico 1 (w_N k),
        ((if d=2*(w_H k) j then (w_kernel k) j m l s t x else 0) + (if d=4*(w_H k) j then 4*(w_kernel k) j m l s t x else 0)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro l hl
    exact aux m l (Finset.mem_range.mp hm) (Finset.mem_range.mp hl)
  rw [Finset.sum_congr rfl swap]
  split_ifs <;> simp [w_mass, Finset.sum_add_distrib, Finset.mul_sum]
private theorem aux_highTent :
  ∀ (w t : ℝ) (hw : 0 < w) (ha : w ≤ 4*t) (hb : 4*t ≤ 3*w), 1/2 ≤ (w_tent) w t := by
  intro w t hw ha hb

  apply le_max_of_le_right
  have h1 : 1/2 ≤ 2*t/w := (le_div_iff₀ hw).mpr (by linarith only [ha])
  have h2 : 2*t/w ≤ 3/2 := (div_le_iff₀ hw).mpr (by linarith only [hb])
  have h3 : |2*t/w-1| ≤ 1/2 := abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩
  linarith only [h3]
private theorem aux_kernelLower :
  ∀ (j m l s t : ℕ) (hv : (w_valid k) j m l) (hs' : s ≤ (w_Q k)^2) (ht' : t ≤ (w_Q k)^2), ((w_H k) j:ℝ)/512 * ((w_A k) j)^2 ≤ ∑ x ∈ Finset.Ico 1 (w_N k), (w_kernel k) j m l s t x := by
  have hP := aux_hP N₀ k S p hk0 hkdef hs hp1
  have hqP := aux_hqP N₀ k S p hk0 hkdef hs hp1
  have hP0 := aux_hP0 N₀ k S p hk0 hkdef hs hp1
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hQH := aux_hQH N₀ k S p hk0 hkdef hs hp1
  have hcoord := aux_hcoord N₀ k S p hk0 hkdef hs hp1
  have htBound := aux_htBound N₀ k S p hk0 hkdef hs hp1
  have highTent := aux_highTent N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j m l s t hv hs' ht'

  let a := (w_coord k) j m l
  let T := Finset.Icc (a-(w_H k) j/16) (a-(w_H k) j/20)
  have hc := hcoord j m l hv.1 hv.2.1 hv.2.2
  change (w_N k)/4 + (w_H k) j ≤ a ∧ 16*(a+4*(w_H k) j) ≤ 5*(w_N k) at hc
  have hq := hQH j
  have hh := hH0 j
  have hcard : (w_H k) j ≤ 128*T.card := by
    unfold T
    rw [Nat.card_Icc]
    omega
  have hsub : T ⊆ Finset.Ico 1 (w_N k) := by
    intro x hx
    simp only [T,Finset.mem_Icc,Finset.mem_Ico] at hx ⊢
    omega
  have hlow (x : ℕ) (hx : x ∈ T) : ((w_A k) j)^2/4 ≤ (w_kernel k) j m l s t x := by
    have hhR : (0:ℝ)<(w_H k) j := by exact_mod_cast hh
    have hw : 0 < ((w_H k) j:ℝ)/8 := by positivity
    have hx' := Finset.mem_Icc.mp hx
    change a-(w_H k) j/16 ≤ x ∧ x ≤ a-(w_H k) j/20 at hx'
    have hlarge : 1024 ≤ (w_H k) j := by
      change 2^10 ≤ (2:ℕ)^(72*k+4*j)
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hl : 1/2 ≤ (w_ltArm k) j m l (x-s) := by
      apply highTent _ _ hw
      · have h : ((w_H k) j:ℝ)+32*((x-s:ℕ):ℝ) ≤ 32*(a:ℝ) := by
          exact_mod_cast (show (w_H k) j+32*(x-s) ≤ 32*a by omega)
        change _ ≤ 4*((a:ℝ)-_)
        linarith only [h]
      · have h : 32*(a:ℝ) ≤ 3*(w_H k) j+32*((x-s:ℕ):ℝ) := by
          exact_mod_cast (show 32*a ≤ 3*(w_H k) j+32*(x-s) by omega)
        change 4*((a:ℝ)-_) ≤ _
        linarith only [h]
    have hr : 1/2 ≤ (w_tent) (((w_H k) j:ℝ)/8) ((a:ℝ)-x-t) := by
      apply highTent _ _ hw
      · have h : ((w_H k) j:ℝ)+32*x+32*t ≤ 32*(a:ℝ) := by
          exact_mod_cast (show (w_H k) j+32*x+32*t ≤ 32*a by omega)
        linarith only [h]
      · have h : 32*(a:ℝ) ≤ 3*(w_H k) j+32*x+32*t := by
          exact_mod_cast (show 32*a ≤ 3*(w_H k) j+32*x+32*t by omega)
        linarith only [h]
    unfold w_kernel
    rw [mul_assoc]
    have hmul := mul_le_mul hl hr (by norm_num) (by linarith only [hl])
    change _ ≤ ((w_A k) j)^2*((w_ltArm k) j m l (x-s)*(w_tent) (((w_H k) j:ℝ)/8) ((a:ℝ)-x-t))
    linarith only [mul_le_mul_of_nonneg_left hmul (sq_nonneg ((w_A k) j))]
  have hc' : ((w_H k) j:ℝ) ≤ 128*T.card := by exact_mod_cast hcard
  calc
    _ ≤ ∑ _x ∈ T, ((w_A k) j)^2/4 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right hc' (sq_nonneg ((w_A k) j))]
    _ ≤ ∑ x ∈ T, (w_kernel k) j m l s t x := Finset.sum_le_sum hlow
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro x _ _
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (htBound _ _).1) (htBound _ _).1
private theorem aux_massLower :
  ∀ (j s t : ℕ) (hj' : j < k) (hs' : s ≤ (w_Q k)^2) (ht' : t ≤ (w_Q k)^2), 2*(w_L k)*(w_H k) j*(w_N k) ≤ (w_mass k) j s t := by
  have hLpos := aux_hLpos N₀ k S p hk0 hkdef hs hp1
  have hLmin := aux_hLmin N₀ k S p hk0 hkdef hs hp1
  have kernelLower := aux_kernelLower N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j s t hj' hs' ht'

  have div1 : 16*(w_P k)*k ∣ (w_N k) := by
    unfold w_P w_N
    rw [show 16 = (2:ℕ)^4 by norm_num]
    conv_lhs => arg 2; rw [hkdef]
    rw [← pow_add, ← pow_add]
    exact pow_dvd_pow _ (by omega)
  have div2 : 32*(w_H k) j ∣ (w_P k) := by
    change 2^5*2^(72*k+4*j) ∣ (2:ℕ)^(80*k)
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  let R := (w_P k)/(32*(w_H k) j)
  have he : 512*k*(w_H k) j*(w_cells k)*R = (w_N k) := by
    calc
      _ = 16*k*(w_cells k)*(32*(w_H k) j*R) := by ring
      _ = 16*k*(w_cells k)*(w_P k) := by rw [show 32*(w_H k) j*R=(w_P k) from Nat.mul_div_cancel' div2]
      _ = 16*(w_P k)*k*(w_cells k) := by ring
      _ = (w_N k) := Nat.mul_div_cancel' div1
  have he' : (512:ℝ)*k*(w_H k) j*(w_cells k)*R = (w_N k) := by exact_mod_cast he
  calc
    _ ≤ ∑ _m ∈ Finset.range (w_cells k), ∑ _l ∈ Finset.range R, ((w_H k) j:ℝ)/512 * ((w_A k) j)^2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      unfold w_A
      rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← he']
      have hh : 0 ≤ (w_L k)*((w_H k) j:ℝ)^2*(w_cells k)*R := by positivity
      linarith only [mul_le_mul_of_nonneg_right hLmin hh, mul_nonneg hLpos.le hh]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro l hl
      exact kernelLower j m l s t ⟨hj',Finset.mem_range.mp hm,Finset.mem_range.mp hl⟩ hs' ht'
private theorem aux_off :
  ∀ (d : ℕ) (hd : (w_dyad) d) (hd' : 2*d ≤ (w_P k))
      (hne : ∀ j < k, d ≠ 2*(w_H k) j ∧ d ≠ 4*(w_H k) j), (w_B k S p) d = 0 := by
  have averageB := aux_averageB N₀ k S p hk0 hkdef hs hp1
  have crossEq := aux_crossEq N₀ k S p hk0 hkdef hs hp1
  intro d hd hd' hne

  have hc (s t : ℕ) (hs' : s ∈ S) (ht' : t ∈ S) : (w_cross k) d s t = 0 := by
    rw [crossEq d s t (hs s hs').1 (hs t ht').1 hd hd']
    apply Finset.sum_eq_zero
    intro j hj'
    obtain ⟨h1,h2⟩ := hne j (Finset.mem_range.mp hj')
    rw [if_neg h1,if_neg h2,add_zero]
  rw [averageB d hd']
  apply Finset.sum_eq_zero
  intro s hs'
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro t ht'
  rw [hc s t hs' ht',hc t s ht' hs',neg_zero,sub_zero,mul_zero]
private theorem aux_hB0 :
  (w_B k S p) 0 = 0 := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have off := aux_off N₀ k S p hk0 hkdef hs hp1

  exact off 0 (.inl rfl) (by omega) (fun j _ => by have := hH0 j; omega)
private theorem aux_powEq :
  ∀ (i j : ℕ) (he : (2:ℕ)^i = 2^j), i = j := by
  intro i j he

  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((Nat.pow_lt_pow_right (by norm_num : 1 < (2:ℕ)) h).ne he)
  · exact h
  · exact False.elim ((Nat.pow_lt_pow_right (by norm_num : 1 < (2:ℕ)) h).ne he.symm)
private theorem aux_p2 :
  ∀ (j : ℕ), 2^(72*k+4*j+1) = 2*(w_H k) j := by
  intro j
  unfold w_H
  rw [pow_succ,Nat.mul_comm]
private theorem aux_p4 :
  ∀ (j : ℕ), 2^(72*k+4*j+2) = 4*(w_H k) j := by
  intro j
  unfold w_H
  rw [pow_add,Nat.mul_comm]
  norm_num
private theorem aux_peaks :
  ∀ (j : ℕ) (hj' : j < k), (w_B k S p) (2*(w_H k) j) ≤ -(4*(w_L k)*(w_H k) j*(w_N k)) ∧ (w_B k S p) (4*(w_H k) j) = 4*(w_B k S p) (2*(w_H k) j) := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hHP := aux_hHP N₀ k S p hk0 hkdef hs hp1
  have averageB := aux_averageB N₀ k S p hk0 hkdef hs hp1
  have crossEq := aux_crossEq N₀ k S p hk0 hkdef hs hp1
  have massLower := aux_massLower N₀ k S p hk0 hkdef hs hp1
  have powEq := aux_powEq N₀ k S p hk0 hkdef hs hp1
  have p2 := aux_p2 N₀ k S p hk0 hkdef hs hp1
  have p4 := aux_p4 N₀ k S p hk0 hkdef hs hp1
  have hp (s : ℕ) (h : s ∈ S) : 0 ≤ p s := (hs s h).2
  intro j hj'

  have h2 : 2*(2*(w_H k) j) ≤ (w_P k) := by have := hHP j hj'; omega
  have h4 : 2*(4*(w_H k) j) ≤ (w_P k) := by have := hHP j hj'; omega
  have hh := hH0 j
  have pick (d s t : ℕ) (hs' : s ∈ S) (ht' : t ∈ S) (hd : d = 2*(w_H k) j ∨ d = 4*(w_H k) j) :
      (w_cross k) d s t = (if d=2*(w_H k) j then (w_mass k) j s t else 0) + (if d=4*(w_H k) j then 4*(w_mass k) j s t else 0) := by
    have hdy : (w_dyad) d := by
      right
      rcases hd with h | h
      · exact ⟨_,h.trans (p2 j).symm⟩
      · exact ⟨_,h.trans (p4 j).symm⟩
    rw [crossEq d s t (hs s hs').1 (hs t ht').1 hdy (by omega)]
    apply Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj')
    intro i _ hij
    have hn : d ≠ 2*(w_H k) i := by
      intro he
      rcases hd with h | h
      · have := powEq _ _ ((p2 i).trans (he.symm.trans (h.trans (p2 j).symm))); omega
      · have := powEq _ _ ((p2 i).trans (he.symm.trans (h.trans (p4 j).symm))); omega
    have hn' : d ≠ 4*(w_H k) i := by
      intro he
      rcases hd with h | h
      · have := powEq _ _ ((p4 i).trans (he.symm.trans (h.trans (p2 j).symm))); omega
      · have := powEq _ _ ((p4 i).trans (he.symm.trans (h.trans (p4 j).symm))); omega
    rw [if_neg hn,if_neg hn',add_zero]
  have low (s t : ℕ) (hs' : s ∈ S) (ht' : t ∈ S) : (w_cross k) (2*(w_H k) j) s t = (w_mass k) j s t := by
    rw [pick _ _ _ hs' ht' (.inl rfl),if_pos rfl,if_neg (by omega),add_zero]
  have high (s t : ℕ) (hs' : s ∈ S) (ht' : t ∈ S) : (w_cross k) (4*(w_H k) j) s t = 4*(w_mass k) j s t := by
    rw [pick _ _ _ hs' ht' (.inr rfl),if_neg (by omega),if_pos rfl,zero_add]
  constructor
  · rw [averageB _ h2]
    let z := -(4*(w_L k)*(w_H k) j*(w_N k))
    have const : (∑ s ∈ S, p s * ∑ t ∈ S, p t * z) = z := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hp1,one_mul,one_mul]
    refine le_trans ?_ (le_of_eq const)
    apply Finset.sum_le_sum
    intro s hs'
    apply mul_le_mul_of_nonneg_left _ (hp s hs')
    apply Finset.sum_le_sum
    intro t ht'
    apply mul_le_mul_of_nonneg_left _ (hp t ht')
    rw [low s t hs' ht',low t s ht' hs']
    unfold z
    linarith only [massLower j s t hj' (hs s hs').1 (hs t ht').1,
      massLower j t s hj' (hs t ht').1 (hs s hs').1]
  · rw [averageB _ h4,averageB _ h2,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s hs'
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro t ht'
    rw [low s t hs' ht',low t s ht' hs',high s t hs' ht',high t s ht' hs']
    ring
private theorem aux_noPeak :
  ∀ (i : ℕ) (hi : 2*2^i ≤ (w_P k))
      (hn : ¬∃ j ∈ (w_J k), i = j+1 ∨ i = j+2), (w_U k S p) i = 0 := by
  have off := aux_off N₀ k S p hk0 hkdef hs hp1
  have hB0 := aux_hB0 N₀ k S p hk0 hkdef hs hp1
  have powEq := aux_powEq N₀ k S p hk0 hkdef hs hp1
  have p2 := aux_p2 N₀ k S p hk0 hkdef hs hp1
  have p4 := aux_p4 N₀ k S p hk0 hkdef hs hp1
  intro i hi hn

  have he : (w_B k S p) (2^i) = 0 := by
    apply off _ (.inr ⟨i,rfl⟩) hi
    intro j hj'
    have hjJ : 72*k+4*j ∈ (w_J k) := Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj',rfl⟩
    constructor
    · intro eq
      exact hn ⟨_,hjJ,.inl (powEq _ _ (eq.trans (p2 j).symm))⟩
    · intro eq
      exact hn ⟨_,hjJ,.inr (powEq _ _ (eq.trans (p4 j).symm))⟩
  unfold w_U
  rw [hB0,he,sub_zero,zero_div]
private theorem aux_val :
  ∀ (j : ℕ) (hj' : j < k), 2*(w_L k) ≤ (w_U k S p) (72*k+4*j+1) ∧
      (w_U k S p) (72*k+4*j+1) + 2*(w_L k) ≤ (w_U k S p) (72*k+4*j+2) := by
  have hH0 := aux_hH0 N₀ k S p hk0 hkdef hs hp1
  have hB0 := aux_hB0 N₀ k S p hk0 hkdef hs hp1
  have p2 := aux_p2 N₀ k S p hk0 hkdef hs hp1
  have p4 := aux_p4 N₀ k S p hk0 hkdef hs hp1
  have peaks := aux_peaks N₀ k S p hk0 hkdef hs hp1
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < (w_N k) := Nat.lt_two_pow_self
  have hN : 16 ≤ (w_N k) := by omega
  intro j hj'

  have hn : (0:ℝ) < (w_N k) := by exact_mod_cast (show 0 < (w_N k) by omega)
  have hh : (0:ℝ) < (w_H k) j := by exact_mod_cast hH0 j
  have h2 : (2:ℝ)^(72*k+4*j+1) = 2*(w_H k) j := by exact_mod_cast p2 j
  have h4 : (2:ℝ)^(72*k+4*j+2) = 4*(w_H k) j := by exact_mod_cast p4 j
  obtain ⟨hlo,hhi⟩ := peaks j hj'
  unfold w_U
  rw [hB0,p2 j,p4 j,h2,h4,hhi]
  have hlow : 2*(w_L k) ≤ (0-(w_B k S p) (2*(w_H k) j))/(2*((w_H k) j:ℝ)*(w_N k)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hlo]
  have hdouble : (0-4*(w_B k S p) (2*(w_H k) j))/(4*((w_H k) j:ℝ)*(w_N k)) = 2*((0-(w_B k S p) (2*(w_H k) j))/(2*((w_H k) j:ℝ)*(w_N k))) := by
    field_simp
    ring
  exact ⟨hlow,by linarith only [hlow,hdouble]⟩
end
end
end WhFiveInternal
open WhFiveInternal

theorem Conjectures.TriangleLogSaving.Wh05 : (open scoped Classical in
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 16 ≤ N ∧
let L := Real.log N
let I := (Finset.range N).filter fun i => 4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
let D := fun (z : ℕ → ℝ) (h x : ℕ) => ∑ r ∈ Finset.Ioc (x-h) x, z r
let ok := fun z : ℕ → ℝ =>
 (∀ n, |z n| ≤ 1 ∧ (n = 0 ∨ N < n → z n = 0)) ∧
 (∑ n ∈ Finset.Icc 1 N, z n) = 0 ∧
 ∀ M h : ℕ, 16 ≤ M → 1 ≤ h → h ≤ M →
 (∑ x ∈ Finset.Ico 1 M, (D z h x)^2) / ((M:ℝ)*h) ≤
 C * min (Real.log M) ((Real.log (2*(M:ℝ)/h))^2)
let a := fun (z : ℕ → ℝ) (i : ℕ) =>
 (∑ x ∈ Finset.Ico 1 N, D z (2^i) x * D z (2^i) (N-x)) / ((2:ℝ)^i*N)
let bad := fun z : ℕ → ℝ => ∀ t : ℝ, 2*L ≤ t → t ≤ 5*L/2 →
 (((I.filter (fun i => t < a z i)).card:ℝ) - ((I.filter (fun i => a z i < -t)).card:ℝ)) ≤ -c*L
∃ z : ℕ → ℝ, ok z ∧ bad z ∧
 (∀ q r : ℕ, 1 ≤ q → q^4 ≤ N → r < q →
  (∑ x ∈ (Finset.Icc 1 N).filter (fun x => x % q=r), z x) = 0) ∧
 (∀ q r b e : ℕ, 1 ≤ q → q^2 ≤ N → r < q → 1 ≤ b → b ≤ e → e ≤ N →
  |∑ x ∈ (Finset.Icc b e).filter (fun x => x % q=r), z x| ≤ C * Real.sqrt (1+((e+1-b:ℕ):ℝ)/q)*L^2)) := by
  classical

  suffices build : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 16 ≤ N ∧
      let L := Real.log N
      let I := (Finset.range N).filter fun i => 4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
      ∃ (F : ℕ → ℝ) (J : Finset ℕ),
      let z := fun n : ℕ => F n - F (n-1)
      let B := fun d : ℕ => ∑ x ∈ Finset.Ico 1 N, F x * F (N-x-d)
      let U := fun i : ℕ => (B 0 - B (2^i)) / ((2:ℝ)^i*N)
      F 0 = 0 ∧ J ⊆ I ∧ c*L ≤ J.card ∧
      (∀ j ∈ J, j+1 ∈ I ∧ j+1 ∉ J ∧ j+2 ∉ J) ∧
      (∀ j ∈ J, U j = 0) ∧ (∀ j ∈ J, 2*L ≤ U (j+1)) ∧
      (∀ j ∈ J, U (j+1) + 2*L ≤ U (j+2)) ∧
      (∀ i, |U i| ≤ L/4 ∨ ∃ j ∈ J, i = j+1 ∨ i = j+2) ∧
      (∀ n, |z n| ≤ 1 ∧ (n = 0 ∨ N < n → z n = 0)) ∧
      (∀ M h : ℕ, 16 ≤ M → 1 ≤ h → h ≤ M →
        (∑ x ∈ Finset.Ico 1 M, (F x - F (x-h))^2) / ((M:ℝ)*h) ≤
        C * min (Real.log M) ((Real.log (2*(M:ℝ)/h))^2)) ∧
      (∀ q r : ℕ, 1 ≤ q → q^4 ≤ N → r < q →
        (∑ x ∈ (Finset.Icc 1 N).filter (fun x => x % q=r), z x) = 0) ∧
      (∀ q r b e : ℕ, 1 ≤ q → q^2 ≤ N → r < q → 1 ≤ b → b ≤ e → e ≤ N →
        |∑ x ∈ (Finset.Icc b e).filter (fun x => x % q=r), z x| ≤ C * Real.sqrt (1+((e+1-b:ℕ):ℝ)/q)*L^2) by
    obtain ⟨c, C, hc, hC, h⟩ := build
    refine ⟨c, C, hc, hC, ?_⟩
    intro N₀
    obtain ⟨N, hmin, hN, F, J, hf, hJI, hj, sep, low, mid, high, supp, hz, he, hq, hr⟩ := h N₀
    refine ⟨N, hmin, hN, ?_⟩
    intro L I D ok a bad
    have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    obtain ⟨hs, hp⟩ := paired I J _ L hL sep low mid high supp
    refine ⟨fun n => F n - F (n-1), ⟨hz, totalZero N hN _ hq, ?_⟩,
      profile N hN F hf I J c L hL hJI hj hs hp, hq, hr⟩
    intro M h' hm hpos hle
    simp only [D, window]
    exact he M h' hm hpos hle

  let C : ℝ := 2^100
  refine ⟨1/100, C, by norm_num, by unfold C; positivity, ?_⟩
  intro N₀
  let k : ℕ := 2^(N₀+100)
  let N : ℕ := 2^(100*k)
  let Q : ℕ := 2^(25*k)
  have hk0 : N₀+100 < k := Nat.lt_two_pow_self
  have hk : 1 ≤ k := by omega
  have hN0 : 100*k < N := Nat.lt_two_pow_self
  have hN : 16 ≤ N := by omega
  have hQ : Q^4 = N := by
    unfold Q N
    rw [← pow_mul, show 25*k*4 = 100*k by omega]
  obtain ⟨S, p, hs, hp1, hu⟩ := shifts Q
  have hp (s : ℕ) (h : s ∈ S) : 0 ≤ p s := (hs s h).2
  refine ⟨N, by omega, hN, ?_⟩
  intro L I
  let J := (Finset.range k).image (fun j => 72*k+4*j)
  obtain ⟨hJI, hj, hsep⟩ := scales k hk
  let H : ℕ → ℕ := fun j => 2^(72*k+4*j)
  let P : ℕ := 2^(80*k)
  let cells := N/(16*P*k)
  let coord := fun (j m l : ℕ) => N/4 + (j*cells+m)*P + 8*H j*l + H j
  let tent := fun (w t : ℝ) => max 0 (1 - |2*t/w-1|)
  let A := fun j => 1024*L*Real.sqrt (H j)
  let pulse := fun (j m l x : ℕ) =>
    let a : ℝ := coord j m l
    let w : ℝ := (H j:ℝ)/8
    A j * (tent w (a-x) - tent w ((x:ℝ)-N+a+2*H j) - 4*tent w ((x:ℝ)-N+a+4*H j))
  let group := fun (j x : ℕ) => ∑ m ∈ Finset.range cells,
    ∑ l ∈ Finset.range (P/(32*H j)), pulse j m l x
  let G := fun x => ∑ j ∈ Finset.range k, group j x
  let F := fun x => ∑ s ∈ S, p s * G (x-s)
  let B := fun d : ℕ => ∑ x ∈ Finset.Ico 1 N, F x * F (N-x-d)
  let U := fun i : ℕ => (B 0 - B (2^i)) / ((2:ℝ)^i*N)
  let g := fun (s x : ℕ) => G (x-s) - G (x-1-s)
  suffices estimates :
      (∀ n, n = 0 ∨ N ≤ n+Q^2 → G n = 0) ∧
      (∀ n, |G n - G (n-1)| ≤ 1) ∧
      (∀ j ∈ J, U j = 0) ∧ (∀ j ∈ J, 2*L ≤ U (j+1)) ∧
      (∀ j ∈ J, U (j+1) + 2*L ≤ U (j+2)) ∧
      (∀ i, |U i| ≤ L/4 ∨ ∃ j ∈ J, i = j+1 ∨ i = j+2) ∧
      (∀ M h : ℕ, 16 ≤ M → 1 ≤ h → h ≤ M → ∀ s ∈ S,
        (∑ x ∈ Finset.Ico 1 M, (G (x-s)-G (x-h-s))^2) ≤
          C * min (Real.log M) ((Real.log (2*(M:ℝ)/h))^2) * ((M:ℝ)*h)) ∧
      (∀ b e : ℕ, 1 ≤ b → b ≤ e → e ≤ N → ∀ s ∈ S,
        |g s b| + |g s e| + (∑ x ∈ Finset.Ico b e, |g s (x+1)-g s x|) ≤ C/2*L^2 ∧
        |∑ x ∈ Finset.Icc b e, g s x| ≤ C/2*L^2 * Real.sqrt ((e+1-b:ℕ):ℝ)) by
    obtain ⟨hG, hg, hlow, hmid, hhigh, hsupport, hE, hAP⟩ := estimates
    obtain ⟨hf, hz, hexact⟩ := smooth N Q S p G hs hp1 hu hG hg
    refine ⟨F, J, hf, hJI, hj, hsep, hlow, hmid, hhigh, hsupport, hz, ?_, ?_, ?_⟩
    · intro M h hm hh hhm
      apply (div_le_iff₀ (by positivity : 0 < (M:ℝ)*h)).mpr
      exact avgEnergy S p G M h _ hp hp1 (hE M h hm hh hhm)
    · intro q r hq hq' hr
      refine hexact q r hq ?_ hr
      by_contra! hlt
      have hlt' : Q^4 < q^4 := Nat.pow_lt_pow_left hlt (by norm_num)
      omega
    · intro q r b e hq _ hr hb he hen
      let T := (Finset.Icc b e).filter (fun x => x % q=r)
      have heq : (∑ x ∈ T, (F x-F (x-1))) = ∑ s ∈ S, p s * ∑ x ∈ T, g s x := by
        simp only [F, g, Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
      rw [heq]
      apply avgAbs S p _ _ hp hp1
      intro s hS
      obtain ⟨htv, hsum⟩ := hAP b e hb he hen s hS
      have ha := apBound (g s) b e q r hb he hq hr (C/2*L^2) (by unfold C; positivity) htv hsum
      exact ha.trans_eq (by ring)

  have outside := aux_outside N₀ k S p hk0 rfl hs hp1
  have unit := aux_unit N₀ k S p hk0 rfl hs hp1
  have hHP := aux_hHP N₀ k S p hk0 rfl hs hp1
  have val := aux_val N₀ k S p hk0 rfl hs hp1
  have localAP := aux_localAP N₀ k S p hk0 rfl hs hp1
  have energy := aux_energy N₀ k S p hk0 rfl hs hp1
  have largeShift := aux_largeShift N₀ k S p hk0 rfl hs hp1
  have hB0 := aux_hB0 N₀ k S p hk0 rfl hs hp1
  have noPeak := aux_noPeak N₀ k S p hk0 rfl hs hp1
  have hLpos := aux_hLpos N₀ k S p hk0 rfl hs hp1
  have hP := aux_hP N₀ k S p hk0 rfl hs hp1
  have hqP := aux_hqP N₀ k S p hk0 rfl hs hp1
  refine ⟨?_, ?_⟩
  · intro n hn
    apply outside
    change n = 0 ∨ w_N k ≤ n + (w_Q k)^2 at hn
    omega

  refine ⟨unit, ?_⟩

  refine ⟨?_,?_,?_,?_,energy,localAP⟩
  · intro i hi
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hi
    have h := hHP j (Finset.mem_range.mp hj')
    apply noPeak
    · change 2*w_H k j ≤ w_P k
      omega
    · rintro ⟨a,ha,he⟩
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
      omega
  · intro i hi
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hi
    exact (val j (Finset.mem_range.mp hj')).1
  · intro i hi
    obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hi
    exact (val j (Finset.mem_range.mp hj')).2
  · intro i
    by_cases hit : ∃ j ∈ J, i = j+1 ∨ i = j+2
    · exact Or.inr hit
    left
    by_cases hi : P ≤ 2^i
    · exact largeShift i hi hB0
    have hi' : i < 80*k := by
      by_contra! h
      exact hi (Nat.pow_le_pow_right (by omega) h)
    have hsmall : 2*2^i ≤ P := by
      rw [Nat.mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by omega) hi'
    have hu0 : U i = 0 := noPeak i hsmall hit
    rw [hu0,abs_zero]
    exact div_nonneg (show 0 ≤ L from hLpos.le) (by norm_num)
