import Conjectures.EdgePublic.HcMinimizingConesAndRationalMomentPoles.Defs

noncomputable section
namespace ConeGF

open Finset

private def layerSum {ι : Type} (F : Finset ι → ℤ) (s : Finset ι) (f : ι → ℕ) (N : ℕ) :=
  ∑ t ∈ range N, F (s.filter fun j => t < f j)

private theorem peel {ι : Type} [DecidableEq ι] (F : Finset ι → ℤ) (s : Finset ι)
    (f : ι → ℕ) (N : ℕ) (i : ι) (hi : f i ≤ N) (hm : ∀ j ∈ s, f i ≤ f j) :
    layerSum F s f N = (f i : ℤ) * F s +
      layerSum F (s.erase i) (fun j => f j - f i) (N - f i) := by
  unfold layerSum
  conv_lhs => arg 1; arg 1; rw [← Nat.add_sub_of_le hi]
  rw [sum_range_add]
  congr 1
  · rw [← nsmul_eq_mul, ← card_range (f i), ← sum_const, card_range]
    apply sum_congr rfl
    intro t ht
    rw [filter_true_of_mem (fun j hj => (mem_range.mp ht).trans_le (hm j hj))]
  · apply sum_congr rfl
    intro t _
    congr 1
    ext j
    simp only [mem_filter, mem_erase]
    by_cases h : j = i
    · subst j
      simp
    · simp only [Ne, h, not_false_eq_true, true_and]
      apply and_congr_right
      intro _
      omega

private theorem layerSum_add {ι : Type} [DecidableEq ι] (F : Finset ι → ℤ) (s : Finset ι)
    (f g : ι → ℕ) (U W : ℕ) (hf : ∀ j ∈ s, f j ≤ U) (hg : ∀ j ∈ s, g j ≤ W)
    (ho : ∀ i ∈ s, ∀ j ∈ s, f i < f j → g i ≤ g j) :
    layerSum F s (fun j => f j + g j) (U + W) = layerSum F s f U + layerSum F s g W := by
  induction s using Finset.strongInductionOn generalizing f g U W with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [layerSum, add_mul]
    obtain ⟨i, hi, hm⟩ := exists_min_image s (fun j => f j + g j) hs
    have hmin (j) (hj : j ∈ s) : f i ≤ f j ∧ g i ≤ g j := by
      have h := hm j hj
      have h₁ := ho i hi j hj
      have h₂ := ho j hj i hi
      omega
    rw [peel F s _ (U+W) i (Nat.add_le_add (hf i hi) (hg i hi)) hm,
        peel F s f U i (hf i hi) (fun j hj => (hmin j hj).1),
        peel F s g W i (hg i hi) (fun j hj => (hmin j hj).2)]
    have hUW : U + W - (f i + g i) = U - f i + (W - g i) := by
      have := hf i hi
      have := hg i hi
      omega
    rw [hUW, Nat.cast_add, add_mul, add_add_add_comm (↑(f i) * F s) _ (↑(g i) * F s)]
    congr 1
    let a j := f j - f i
    let b j := g j - g i
    rw [← ih (s.erase i) (erase_ssubset hi) a b (U-f i) (W-g i)
      (fun j hj => Nat.sub_le_sub_right (hf j (mem_of_mem_erase hj)) _)
      (fun j hj => Nat.sub_le_sub_right (hg j (mem_of_mem_erase hj)) _)
      (fun j hj k hk hjk => Nat.sub_le_sub_right
        (ho j (mem_of_mem_erase hj) k (mem_of_mem_erase hk) (by unfold a at hjk; omega)) _)]
    unfold layerSum
    apply sum_congr rfl
    intro t _
    congr 1
    ext j
    rw [mem_filter, mem_filter]
    apply and_congr_right
    intro hj
    obtain ⟨h₁, h₂⟩ := hmin j (mem_of_mem_erase hj)
    unfold a b
    dsimp only
    omega

variable {r p K : ℕ}

private def cutoff (p K : ℕ) (n : N r) (i : Fin r × Fin K) :=
  (n i.1 - 1) / p ^ i.2.val

private def stride (p K : ℕ) (v : N r) (i : Fin r × Fin K) :=
  v i.1 / p ^ i.2.val

private def activeValue (K : ℕ) (m : N r → ℤ) (s : Finset (Fin r × Fin K)) :=
  m (fun i => ((List.range K).filter (fun a =>
    if h : a < K then decide ((i, ⟨a,h⟩) ∈ s) else false)).length)

private theorem V_layers (hp : 2 ≤ p) (m : N r → ℤ) (hm : m 0 = 0) (n : N r)
    (U : ℕ) (hU : ∀ i, n i ≤ U) :
    V p K m n = layerSum (activeValue K m) univ (cutoff p K n) U := by
  unfold V layerSum
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  let Z := univ.sup n
  have hZ : Z ≤ U := Finset.sup_le fun i _ => hU i
  have he : activeValue K m ∅ = 0 := by
    simpa [activeValue, Pi.zero_def] using hm
  trans ∑ t ∈ range Z, activeValue K m (univ.filter fun j => t < cutoff p K n j)
  · apply sum_congr rfl
    intro t _
    unfold activeValue
    congr 1
    funext i
    apply congrArg List.length
    apply List.filter_congr
    intro a ha
    have hak := List.mem_range.mp ha
    have hpa : 0 < p ^ a := pow_pos (by omega) _
    rw [dite_eq_left hak]
    apply decide_eq_decide.mpr
    rw [mem_filter, and_iff_right (mem_univ _)]
    change _ ↔ t+1 ≤ (n i - 1) / p ^ a
    rw [Nat.le_div_iff_mul_le hpa]
    have hpos : 0 < (t+1) * p^a := Nat.mul_pos (Nat.succ_pos t) hpa
    omega
  · refine sum_subset (range_mono hZ) ?_
    intro t _ ht
    rw [show (univ.filter fun j => t < cutoff p K n j) = ∅ from ?_, he]
    apply filter_eq_empty_iff.mpr
    intro j _
    have hj : n j.1 ≤ Z := le_sup (mem_univ _)
    have hc : cutoff p K n j ≤ n j.1 :=
      (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    simp only [mem_range] at ht
    omega

private theorem stride_eq (hp : 2 ≤ p) {n v : N r} (hd : dirOK p K n v)
    (i : Fin r × Fin K) : (stride p K v i : ℝ) = B p K (X v) i := by
  unfold B X
  have hpos : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  apply (eq_div_iff (pow_pos hpos _).ne').mpr
  have hdv : p ^ i.2.val ∣ v i.1 :=
    (pow_dvd_pow p i.2.isLt.le).trans (hd.2.2 _)
  exact_mod_cast Nat.div_mul_cancel hdv

private theorem coorder (hp : 2 ≤ p) {n v y : N r} (hd : dirOK p K n v)
    (hy : ∀ i, n i ≤ y i ∧ y i ≤ n i + 1)
    (i j : Fin r × Fin K) (h : cutoff p K y i < cutoff p K y j) :
    stride p K v i ≤ stride p K v j := by
  suffices h' : B p K (X n) i ≤ B p K (X n) j by
    have h'' := hd.2.1 i j h'
    rw [← stride_eq hp hd, ← stride_eq hp hd] at h''
    exact_mod_cast h''
  have hpos : 0 < p := by omega
  have hi : n i.1 ≤ cutoff p K y j * p ^ i.2.val := by
    have h1 := Nat.lt_mul_div_succ (y i.1 - 1) (pow_pos hpos i.2.val)
    have h2 := Nat.mul_le_mul_left (p ^ i.2.val) (Nat.succ_le_of_lt h)
    rw [mul_comm (cutoff p K y j)]
    have := (hy i.1).1
    have h3 := h1.trans_le h2
    omega
  have hj : cutoff p K y j * p ^ j.2.val ≤ n j.1 :=
    (Nat.div_mul_le_self _ _).trans (by have := (hy j.1).2; omega)
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hpos
  unfold B X
  refine le_trans (b := (cutoff p K y j : ℝ))
    ((div_le_iff₀ (pow_pos hpr _)).mpr ?_) ((le_div_iff₀ (pow_pos hpr _)).mpr ?_)
  · exact_mod_cast hi
  · exact_mod_cast hj

private theorem cutoff_add (hp : 2 ≤ p) {n v y : N r} (hd : dirOK p K n v)
    (hy : ∀ i, n i ≤ y i ∧ y i ≤ n i + 1) :
    cutoff p K (y + v) = fun j => cutoff p K y j + stride p K v j := by
  funext j
  unfold cutoff stride
  rw [Pi.add_apply]
  by_cases h : y j.1 = 0
  · have h0 := hd.1 j.1 (by have := (hy j.1).1; omega)
    simp [h0]
  · have hdv : p ^ j.2.val ∣ v j.1 :=
      (pow_dvd_pow p j.2.isLt.le).trans (hd.2.2 _)
    have hpa : 0 < p ^ j.2.val := pow_pos (by omega) _
    rw [show y j.1 + v j.1 - 1 = y j.1 - 1 + v j.1 by omega]
    conv_lhs => arg 1; arg 2; rw [← Nat.div_mul_cancel hdv]
    rw [Nat.add_mul_div_right _ _ hpa]

private def incV (p K : ℕ) (m : N r → ℤ) (v : N r) :=
  layerSum (activeValue K m) univ (stride p K v) (univ.sup v)

private theorem V_add (hp : 2 ≤ p) {n v y : N r} (hd : dirOK p K n v)
    (hy : ∀ i, n i ≤ y i ∧ y i ≤ n i + 1) (m : N r → ℤ) (hm : m 0 = 0) :
    V p K m (y+v) = V p K m y + incV p K m v := by
  rw [V_layers hp m hm (y+v) (univ.sup y + univ.sup v)
        (fun i => Nat.add_le_add (le_sup (mem_univ i)) (le_sup (mem_univ i))),
      V_layers hp m hm y (univ.sup y) (fun i => le_sup (mem_univ i)), cutoff_add hp hd hy]
  exact layerSum_add _ _ _ _ _ _
    (fun j _ => (Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans (le_sup (mem_univ _))))
    (fun j _ => (Nat.div_le_self _ _).trans (le_sup (mem_univ _)))
    (fun i _ j _ => coorder hp hd hy i j)

private theorem B_shift (n v : N r) (i : Fin r × Fin K) :
    B p K (X (n + v)) i = B p K (X n) i + B p K (X v) i := by
  simp [B, X, add_div]

private theorem dir_step {n v : N r} (hd : dirOK p K n v) :
    dirOK p K (n + v) v := by
  refine ⟨fun i hi => ?_, ?_, hd.2.2⟩
  · rw [Pi.add_apply] at hi
    omega
  · intro i j hij
    rw [B_shift, B_shift] at hij
    by_contra! h
    have hn : B p K (X n) j < B p K (X n) i :=
      lt_of_not_ge fun e => h.not_ge (hd.2.1 i j e)
    exact (add_lt_add hn h).not_ge hij

private theorem H_step {H : E r → ℝ} (hH : piece p K H)
    {n v : N r} (hd : dirOK p K n v) : H (X (n+v)) = H (X n) + H (X v) := by
  have hq (w : N r) : X w ∈ Q r := fun i => Nat.cast_nonneg _
  obtain ⟨c, hc⟩ := hH (X n) (hq n)
  have hnv : ∀ i j, B p K (X n) i ≤ B p K (X n) j →
      B p K (X (n + v)) i ≤ B p K (X (n + v)) j := by
    intro i j hij
    rw [B_shift, B_shift]
    exact add_le_add hij (hd.2.1 i j hij)
  rw [hc _ (hq (n+v)) hnv, hc _ (hq n) (fun _ _ e => e), hc _ (hq v) hd.2.1]
  simp [X, mul_add, sum_add_distrib]

private theorem inc_eq (hp : 2 ≤ p) {H : E r → ℝ} (hH : piece p K H)
    (m : N r → ℤ) (hm : m 0 = 0)
    (hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |(V p K m n : ℝ) - H (X n)| ≤ C)
    {n v : N r} (hd : dirOK p K n v) : (incV p K m v : ℝ) = H (X v) := by
  obtain ⟨C, _, hC⟩ := hC
  let err (y : N r) := (V p K m y : ℝ) - H (X y)
  let d := (incV p K m v : ℝ) - H (X v)
  have hiter (k : ℕ) : ∃ y, dirOK p K y v ∧ err y = err n + k * d := by
    induction k with
    | zero => exact ⟨n, hd, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨y+v, dir_step hy, ?_⟩
      have hstep : err (y+v) = err y + d := by
        unfold err d
        rw [V_add hp hy (fun i => ⟨le_rfl, Nat.le_succ _⟩) m hm,
            Int.cast_add, H_step hH hy]
        ring
      rw [hstep, e, Nat.cast_succ]
      ring
  by_contra h
  have hdpos : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨k,hk⟩ := exists_nat_gt ((C+C)/|d|)
  obtain ⟨y, _, hy⟩ := hiter k
  have hb : (k : ℝ)*|d| ≤ C+C := by
    rw [← abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k), ← abs_mul, eq_sub_of_add_eq'
      hy.symm]
    exact (abs_sub _ _).trans (add_le_add (hC y) (hC n))
  exact (div_lt_iff₀ hdpos |>.mp hk).not_ge hb

private def raised (n : N r) (A : Finset (Fin r)) : N r :=
  fun i => n i + if i ∈ A then 1 else 0

private theorem raised_bounds (n : N r) (A : Finset (Fin r)) :
    ∀ i, n i ≤ raised n A i ∧ raised n A i ≤ n i + 1 := by
  intro i
  unfold raised
  split <;> omega

private theorem tail_kernel (n y : N r) (a : ℝ) :
    (∑ A : Finset (Fin r), (-1 : ℝ)^A.card * (if raised n A ≤ y then a else 0)) =
      if y = n then a else 0 := by
  classical
  by_cases h : n ≤ y
  · let T := univ.filter fun i => n i < y i
    have hiff (A : Finset (Fin r)) : raised n A ≤ y ↔ A ∈ T.powerset := by
      rw [mem_powerset]
      constructor
      · intro hA i hi
        have hu := hA i
        simp only [raised, ite_eq_left hi] at hu
        exact mem_filter.mpr ⟨mem_univ _, hu⟩
      · intro hA i
        by_cases hi : i ∈ A
        · simpa only [raised, ite_eq_left hi] using
            (show n i + 1 ≤ y i from (mem_filter.mp (hA hi)).2)
        · simpa [raised, hi] using h i
    have hT : T = ∅ ↔ y = n := by
      constructor
      · intro e
        apply le_antisymm _ h
        intro i
        exact le_of_not_gt fun hi => by
          have : i ∈ T := mem_filter.mpr ⟨mem_univ _, hi⟩
          simp [e] at this
      · rintro rfl
        simp [T]
    have halt : (∑ A ∈ T.powerset, (-1 : ℝ)^A.card) = if T = ∅ then 1 else 0 := by
      exact_mod_cast (sum_powerset_neg_one_pow_card (x := T))
    simp only [hiff, mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter, ← sum_mul, halt]
    simp [hT]
  · have hn : y ≠ n := fun e => h (le_of_eq e.symm)
    have hno (A : Finset (Fin r)) : ¬ raised n A ≤ y :=
      fun e => h (le_trans (show n ≤ raised n A from fun i => (raised_bounds n A i).1) e)
    simp [hno, hn]

private theorem inversion (μ : N r → ℝ) (hμ : ∀ n, 0 ≤ μ n) (hs : HasSum μ 1) (n : N r) :
    μ n = ∑ A : Finset (Fin r), (-1 : ℝ)^A.card * tail μ (raised n A) := by
  let f (A : Finset (Fin r)) (y : N r) :=
    (-1 : ℝ)^A.card * (if raised n A ≤ y then μ y else 0)
  have hf (A : Finset (Fin r)) (_ : A ∈ univ) : Summable (f A) := by
    apply Summable.mul_left
    exact Summable.of_nonneg_of_le (fun i => by split <;> simp [hμ])
      (fun i => by split <;> simp [hμ]) hs.summable
  calc
    μ n = ∑' y, if y = n then μ y else 0 := (tsum_ite_eq n μ).symm
    _ = ∑' y, ∑ A, f A y := tsum_congr fun y => (tail_kernel n y (μ y)).symm
    _ = _ := by
      rw [Summable.tsum_finsetSum hf]
      simp only [f, tsum_mul_left, tail]
theorem layer : ∀ (r p K q : ℕ), 2 ≤ p → 0 < K → 2 ≤ q → ∀ (H : E r → ℝ), piece p K H →
 ∀ (m : N r → ℤ) (μ : N r → ℝ), m 0 = 0 → (∀ n, 0 ≤ μ n) → HasSum μ 1 →
 (∀ n, tail μ n = (q : ℝ) ^ (-V p K m n)) →
 (∃ C : ℝ, 0 ≤ C ∧ ∀ n, |(V p K m n : ℝ) - H (X n)| ≤ C) →
 (∀ n, μ n = ∑ A : Finset (Fin r), (-1 : ℝ)^A.card *
   tail μ (fun i => n i + if i ∈ A then 1 else 0)) ∧ law p K q H μ := by
  intro r p K q hp _hK hq H hH m μ hm hμ hs ht hC
  have inv := inversion μ hμ hs
  refine ⟨inv, ?_, ?_⟩
  · intro n
    refine ⟨∑ A : Finset (Fin r), (-1 : ℚ)^A.card *
        (q : ℚ)^(-V p K m (raised n A)), ?_⟩
    rw [inv n]
    simp only [ht, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg,
      Rat.cast_one, Rat.cast_zpow, Rat.cast_natCast]
  · intro n v _hv hd
    have he := inc_eq hp hH m hm hC hd
    rw [← he, ← Int.cast_neg, Real.rpow_intCast]
    refine ⟨⟨(q : ℚ)^(-incV p K m v), by simp⟩, ?_⟩
    rw [inv (n+v), inv n, sum_mul]
    apply sum_congr rfl
    intro A _
    have hra : raised (n+v) A = raised n A + v := by
      funext i
      simp [raised, add_right_comm]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    rw [hra, ht, ht, V_add hp hd (raised_bounds n A) m hm, neg_add, zpow_add₀ hq0,
      mul_assoc]
end ConeGF
