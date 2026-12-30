import Conjectures.Bsd.PortErStripZeroFree.L025
import Conjectures.Bsd.PortErStripZeroFree.L030
import Conjectures.Bsd.PortErStripZeroFree.L035

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- PlanarCrossing/Compression/Digits.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Round

variable {T ι : Type}

def push (a b d e : ℤ) (c : Counter) : Counter
  | 0 => c 0 + a
  | 1 => c 1 + b
  | 2 => d
  | 3 => e
  | i + 4 => c i

lemma push_add (a b d e a' b' d' e' : ℤ) (c c' : Counter) :
    push a b d e c + push a' b' d' e' c' = push (a + a') (b + b') (d + d') (e + e') (c + c') := by
  ext (_ | _ | _ | _ | i) <;> simp [push] <;> ring

lemma push_zero : push 0 0 0 0 0 = 0 := by ext (_ | _ | _ | _ | i) <;> rfl

lemma smul_push (n : ℕ) (a b d e : ℤ) (c : Counter) :
    n • push a b d e c = push (n * a) (n * b) (n * d) (n * e) (n • c) := by
  ext (_ | _ | _ | _ | i) <;> simp [push, mul_add]

lemma sum_map_push (R : Multiset T) (a b d e : T → ℤ) (c : T → Counter) :
    (R.map fun t => push (a t) (b t) (d t) (e t) (c t)).sum =
      push (R.map a).sum (R.map b).sum (R.map d).sum (R.map e).sum (R.map c).sum := by
  induction R using Multiset.induction with
  | empty => exact push_zero.symm
  | cons t R ih => simp [ih, push_add]

lemma sum_push (s : Finset T) (a b d e : T → ℤ) (c : T → Counter) : ∑ t ∈ s, push (a t) (b t) (d t) (e t) (c t) =
    push (∑ t ∈ s, a t) (∑ t ∈ s, b t) (∑ t ∈ s, d t) (∑ t ∈ s, e t) (∑ t ∈ s, c t) := sum_map_push ..

lemma push_nonneg {a b d e : ℤ} {c : Counter} :
    0 ≤ push a b d e c ↔ 0 ≤ c ∧ 0 ≤ c 0 + a ∧ 0 ≤ c 1 + b ∧ 0 ≤ d ∧ 0 ≤ e :=
  ⟨fun h => ⟨fun i => h (i + 4), h 0, h 1, h 2, h 3⟩, fun ⟨h, h0, h1, h2, h3⟩ => by
    rintro (_ | _ | _ | _ | i); exacts [h0, h1, h2, h3, h i]⟩

def tagCount (τ : Term) (c : Counter) : Counter := push (-τ.j - τ.ν) τ.neg.toNat (c 0 - τ.j) (-τ.error.toNat) c

lemma two_zpow_sum (s : Finset T) (f : T → ℤ) : (2 : ℝ) ^ ∑ t ∈ s, f t = ∏ t ∈ s, 2 ^ f t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, prod_cons, zpow_add₀ two_ne_zero, ih]

lemma zpow_mem_bot {a : ℝ} (ha : a ∈ (⊥ : Subring ℝ)) {n : ℤ} (hn : 0 ≤ n) : a ^ n ∈ (⊥ : Subring ℝ) := by
  lift n to ℕ using hn; exact pow_mem ha n

structure Digits {s : ℕ} (τ : Fin s → Term) (ys : List ℕ) (F : ℕ) (β D : ℝ) : Prop where
  sum : (F : ℝ) = ∑ i, 2 ^ (τ i).j * (τ i).value ys
  int : ∀ j, ∃ z : ℤ, ∑ i with (τ i).j = j, (τ i).value ys = z
  le : ∑ i, |(τ i).value ys| * β ^ (τ i).error.toNat ≤ D

lemma agree_prod [Fintype ι] {s : ι → ℕ} (τ : ∀ t, Fin (s t) → Term) (ys : ι → List ℕ) (F : ι → ℕ) (cnt : ι → Counter)
    {β D : ℝ} (hβ : 1 ≤ β) (H : ∀ t, Digits (τ t) (ys t) (F t) β D) (c₀ : Counter) (E : ℕ) :
    Agree (if 0 ≤ c₀ + ∑ t, cnt t then D ^ Fintype.card ι / β ^ E else 0)
      (eval (push 0 0 (c₀ 0) E c₀) (∏ t, ∑ i, (τ t i).N (ys t) • mono (tagCount (τ t i) (cnt t))))
      (eval c₀ (∏ t, F t • mono (cnt t))) := by
  simp only [Fintype.prod_sum, map_sum, prod_smul, prod_mono, map_nsmul, eval_mono]
  let J (σ : ∀ t, Fin (s t)) : ℕ := ∑ t, (τ t (σ t)).j
  let ν (σ : ∀ t, Fin (s t)) : ℤ := ∑ t, (τ t (σ t)).ν
  let sg (σ : ∀ t, Fin (s t)) : ℕ := ∑ t, (τ t (σ t)).neg.toNat
  let er (σ : ∀ t, Fin (s t)) : ℕ := ∑ t, (τ t (σ t)).error.toNat
  let N (σ : ∀ t, Fin (s t)) : ℕ := ∏ t, (τ t (σ t)).N (ys t)
  let v (σ : ∀ t, Fin (s t)) : ℝ := ∏ t, (τ t (σ t)).value (ys t)
  generalize hc : c₀ + ∑ t, cnt t = c
  have e1 (σ : ∀ t, Fin (s t)) : push 0 0 (c₀ 0) E c₀ + ∑ t, tagCount (τ t (σ t)) (cnt t) =
      push (-J σ - ν σ) (sg σ) (c 0 - J σ) (E - er σ) c := by
    simp only [tagCount, sum_push, push_add, ← hc]
    congr 1 <;> simp [J, ν, sg, er] <;> ring
  simp only [e1]
  split_ifs with h0
  swap
  · simpa [weight, push_nonneg, h0] using Agree.refl 0
  have h1 : 0 ≤ c 1 := h0 1
  have hv (σ) : v σ = (-1) ^ sg σ * 2 ^ ν σ * N σ := by
    simp only [v, Term.value, prod_mul_distrib, prod_pow_eq_pow_sum, ν, two_zpow_sum, N, Nat.cast_prod, sg]
  let W (σ) : ℝ := (-1) ^ c 1 * 2 ^ (J σ - c 0) * v σ
  have e2 (σ) : N σ • weight (push (-J σ - ν σ) (sg σ) (c 0 - J σ) (E - er σ) c) =
      if J σ ≤ c 0 ∧ J σ + ν σ ≤ c 0 ∧ er σ ≤ E then W σ else 0 := by
    simp only [weight, push_nonneg, h0, true_and, smul_ite, smul_zero]
    refine if_congr (by omega) ?_ rfl
    simp only [push, W, hv]
    rw [show -(c 0 + (-J σ - ν σ)) = J σ - c 0 + ν σ by ring, zpow_add₀ two_ne_zero, zpow_add₀ (by norm_num)]
    simp; ring
  have e3 : (∏ t, F t) • weight c = ∑ σ, W σ := by
    simp only [nsmul_eq_mul, Nat.cast_prod, fun t => (H t).sum, Fintype.prod_sum, sum_mul, weight, h0, ↓reduceIte]
    refine sum_congr rfl fun σ _ => ?_
    simp only [prod_mul_distrib, prod_pow_eq_pow_sum, W, sub_eq_add_neg, zpow_add₀ (two_ne_zero (α := ℝ)), zpow_natCast, J, v]
    ring
  have two : (2 : ℝ) ∈ (⊥ : Subring ℝ) := ofNat_mem _ 2
  have neg : (-1 : ℝ) ∈ (⊥ : Subring ℝ) := neg_mem (one_mem _)
  have i1 : ∑ σ, (if J σ ≤ c 0 then 0 else W σ) ∈ (⊥ : Subring ℝ) := by
    rw [← sum_fiberwise_of_maps_to (g := fun (σ : ∀ t, Fin (s t)) t => (τ t (σ t)).j) fun σ => mem_image_of_mem _]
    refine sum_mem fun j _ => ?_
    rw [sum_congr rfl (g := fun σ => (if (∑ t, j t : ℕ) ≤ c 0 then 0 else (-1) ^ c 1 * 2 ^ ((∑ t, j t : ℕ) - c 0)) * v σ),
      ← mul_sum]
    · refine mul_mem ?_ ?_
      · split; exact zero_mem _; exact mul_mem (zpow_mem_bot neg h1) (zpow_mem_bot two (by omega))
      · have : ∏ t, ∑ i with (τ t i).j = j t, (τ t i).value (ys t) ∈ (⊥ : Subring ℝ) :=
          prod_mem fun t _ => Subring.mem_bot.2 (((H t).int _).imp fun _ => Eq.symm)
        rw [prod_univ_sum] at this
        convert this using 2; ext σ; simp [funext_iff]
    · intro σ hσ; obtain rfl := (mem_filter.1 hσ).2; simp only [ite_mul, zero_mul, W, J]
  have i2 : ∑ σ, (if J σ ≤ c 0 ∧ ¬ J σ + ν σ ≤ c 0 then W σ else 0) ∈ (⊥ : Subring ℝ) := by
    refine sum_mem fun σ _ => ?_
    split
    · rw [show W σ = (-1) ^ c 1 * 2 ^ (J σ - c 0 + ν σ) * (-1) ^ sg σ * N σ by
        simp only [W, hv, zpow_add₀ (two_ne_zero (α := ℝ))]; ring]
      exact mul_mem (mul_mem (mul_mem (zpow_mem_bot neg h1) (zpow_mem_bot two (by omega))) (pow_mem neg _))
        (natCast_mem _ _)
    · exact zero_mem _
  obtain ⟨z, hz⟩ := Subring.mem_bot.1 (add_mem i1 i2)
  refine ⟨-z, ?_⟩
  rw [sum_congr rfl fun σ _ => e2 σ, e3, Int.cast_neg, hz, sub_neg_eq_add, ← sum_sub_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  calc _ ≤ ∑ σ, |v σ| * β ^ er σ / β ^ E := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    _ = (∏ t, ∑ i, |(τ t i).value (ys t)| * β ^ (τ t i).error.toNat) / β ^ E := by
      simp only [Fintype.prod_sum, sum_div, prod_mul_distrib, prod_pow_eq_pow_sum, v, er, abs_prod]
    _ ≤ (∏ t : ι, D) / β ^ E := by gcongr with t; exact (H t).le
    _ = _ := by simp
  have pos : 0 ≤ |v σ| * β ^ er σ / β ^ E := by positivity
  by_cases a : J σ ≤ c 0; swap; simpa [a] using pos
  by_cases b : J σ + ν σ ≤ c 0; swap; simpa [a, b] using pos
  by_cases d : er σ ≤ E; simpa [a, b, d] using pos
  calc _ = 2 ^ (J σ - c 0) * |v σ| := by simp [a, b, d, W]
    _ ≤ |v σ| := mul_le_of_le_one_left (abs_nonneg _) (zpow_le_one_of_nonpos₀ one_le_two (by omega))
    _ ≤ _ := by rw [le_div_iff₀ (by positivity)]; gcongr; omega

lemma agree_multiset {s : T → ℕ} (τ : ∀ t, Fin (s t) → Term) (ys : T → List ℕ) (F : T → ℕ) (cnt : T → Counter)
    {β D : ℝ} (hβ : 1 ≤ β) (H : ∀ t, Digits (τ t) (ys t) (F t) β D) (c : Counter) (E : ℕ) (R : Multiset T) :
    Agree (if 0 ≤ c + (R.map cnt).sum then D ^ R.card / β ^ E else 0)
      (eval (push 0 0 (c 0) E c) (R.map fun t => ∑ i, (τ t i).N (ys t) • mono (tagCount (τ t i) (cnt t))).prod)
      (eval c (R.map fun t => F t • mono (cnt t)).prod) := by
  obtain ⟨n, f, rfl⟩ : ∃ (n : ℕ) (f : Fin n → T), univ.val.map f = R :=
    ⟨_, R.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  simp only [Multiset.map_map, Multiset.card_map]
  exact agree_prod (fun i => τ (f i)) (ys ∘ f) (F ∘ f) (cnt ∘ f) hβ (fun i => H _) c E

lemma agree_frame {S : Box (ℕ × ℕ)} {h w : ℕ} (hS : ∀ y, (S.diagrams (legWords (numLegs h w) y)).Finite)
    {s : S.Tile → ℕ} (τ : ∀ t, Fin (s t) → Term) (ys : S.Tile → List ℕ) (F : S.Tile → ℕ) (cnt : S.Tile → Counter)
    {β D A U : ℕ} (H : ∀ t, Digits (τ t) (ys t) (F t) (2 ^ β) (2 ^ D)) (hA : Fintype.card S.Tile ≤ 2 ^ A) (c : Counter)
    (hU : ∀ R : Multiset S.Tile, 0 ≤ c + (R.map cnt).sum → R.card ≤ U) (E n : ℕ)
    (hn : (D + A + 1) * U + (w * h + 1) * 2 ^ h + n ≤ β * E) (x : ℕ → ℕ) :
    Agree (2⁻¹ ^ n)
      (eval (push 0 0 (c 0) E c) (frameSum S h w x fun t => ∑ i, (τ t i).N (ys t) • mono (tagCount (τ t i) (cnt t))))
      (eval c (frameSum S h w x fun t => F t • mono (cnt t))) := by
  let z : ℝ := (2 ^ (A + 1))⁻¹
  have hz := frameSum_const_le hS x (z := z) (by positivity) (by
    rw [mul_inv_le_iff₀ (by positivity), pow_succ]
    linarith [show (Fintype.card S.Tile : ℝ) ≤ 2 ^ A by exact_mod_cast hA])
  refine Agree.mono (ε := (2 ^ (D + A + 1)) ^ U / (2 ^ β) ^ E * frameSum S h w x fun _ => z) ?_ ?_
  · simp only [frameSum_eq hS, map_sum, mul_sum]
    refine Agree.sum fun y _ => Agree.sum fun R _ => ?_
    generalize ∑ i, R i = R
    refine (agree_multiset τ ys F cnt (one_le_pow₀ one_le_two) H c E R).mono ?_
    rw [Multiset.map_const', Multiset.prod_replicate]
    split_ifs with h0
    · rw [show (2 : ℝ) ^ D = 2 ^ (D + A + 1) * z by simp only [z]; field_simp; ring, mul_pow, mul_div_right_comm]
      gcongr; exacts [one_le_pow₀ one_le_two, hU R h0]
    · positivity
  · grw [hz]
    rw [div_mul_eq_mul_div, inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [← pow_mul, ← pow_add, one_mul]
    exact pow_le_pow_right₀ one_le_two hn

end GaussianFoundations.Seed.Round
end
end

-- PlanarCrossing/Compression/InductionStep.lean
section
open Classical Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Round

variable {T : Type} {b r r' n n' h w : ℕ} {P : CountedTileSet}

lemma fits_mono (hP : P.Fits b r n) (hr : r ≤ r') (hn : n ≤ n') : P.Fits b r' n' where
  good x R hR := ⟨(hP.good x R hR).1.trans (Nat.pow_le_pow_right two_pos hr), (hP.good x R hR).2⟩
  tight := hP.tight
  deg := hP.deg
  card := hP.card.trans (Nat.pow_le_pow_right two_pos hn)
  count_le t j := (hP.count_le t j).trans (pow_le_pow_right₀ one_le_two hr)
  start_le j := (hP.start_le j).trans (pow_le_pow_right₀ one_le_two hr)
  count_zero t j hj := hP.count_zero t j (hr.trans hj)
  start_zero j hj := hP.start_zero j (hr.trans hj)

lemma push_le {a b d e X Y : ℤ} {c : Counter} (hc : ∀ j, |c j| ≤ X) (ha : X + |a| ≤ Y) (hb : X + |b| ≤ Y) (hd : |d| ≤ Y)
    (he : |e| ≤ Y) : ∀ j, |push a b d e c j| ≤ Y
  | 0 => (abs_add_le _ _).trans (by linarith [hc 0])
  | 1 => (abs_add_le _ _).trans (by linarith [hc 1])
  | 2 => hd
  | 3 => he
  | j + 4 => (hc j).trans (by linarith [abs_nonneg a])

lemma push_eq_zero {a b d e : ℤ} {c : Counter} (hc : ∀ j, r ≤ j → c j = 0) (j : ℕ) (hj : r + 4 ≤ j) :
    push a b d e c j = 0 := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
  exact hc j (by omega)

lemma exists_sized {V : ℕ} (hP : P.Fits b r n) (hV : P.Size h w V) (hr : V ≤ 2 ^ r) :
    ∃ P' : CountedTileSet, P'.Fits b (r + 4) n ∧ (∀ t, P'.count t 2 = -1) ∧ P'.start 2 = V ∧ ∀ x, P'.value h w x = P.value h w x := by
  have h1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ one_le_two
  have h2 : (V : ℤ) ≤ 2 ^ r := by exact_mod_cast hr
  refine ⟨⟨P.toBox, fun t => push 0 0 (-1) 0 (P.count t), push 0 0 V 0 P.start⟩,
    ⟨(fits_mono hP (Nat.le_add_right r 4) le_rfl).good, hP.tight, hP.deg, hP.card, fun t => ?_, ?_,
      fun t => push_eq_zero (hP.count_zero t), push_eq_zero hP.start_zero⟩, fun _ => rfl, rfl,
    fun x => finsum_mem_congr rfl fun p hp => ?_⟩
  · apply push_le (hP.count_le t) <;> simp only [abs_zero, abs_neg, abs_one, pow_add] <;> linarith
  · apply push_le hP.start_le <;> simp only [abs_zero, Nat.abs_cast, pow_add] <;> linarith
  · have := hV x p hp
    simp only [CountedTileSet.diagramCounter, sum_map_push, push_add, sum_push] at this ⊢
    generalize ∑ i, (P.start + ((p.2 i).map P.count).sum) = c at this ⊢
    simp only [weight, push_nonneg]
    refine if_congr (and_iff_left_of_imp fun h0 => ⟨by simpa using h0 0, by simpa using h0 1, ?_, by simp⟩)
      (by simp [push]) rfl
    have := this h0
    zify at this
    simpa [sum_add_distrib] using this

lemma card_counts (hP : P.Fits b r n) : #(univ.image P.count) ≤ 2 ^ ((r + 2) * r) := by
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin r => Icc (-2 ^ r : ℤ) (2 ^ r))
    (fun c j => c j) ?_ ?_).trans ?_
  · rw [coe_image]; rintro _ ⟨t, -, rfl⟩
    exact Fintype.mem_piFinset.2 fun j => mem_Icc.2 (abs_le.1 (hP.count_le t j))
  · rw [coe_image]; rintro _ ⟨t, -, rfl⟩ _ ⟨t', -, rfl⟩ e
    ext j
    obtain hj | hj := lt_or_ge j r
    · exact congrFun e ⟨j, hj⟩
    · rw [hP.count_zero t j hj, hP.count_zero t' j hj]
  · rw [Fintype.card_piFinset_const, pow_mul, Int.card_Icc]
    gcongr
    have : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ one_le_two
    rw [Int.toNat_le]; push_cast; rw [pow_add]; linarith

lemma exists_digits (hT : TreesClaim) (hX : CrossingBuilt) : ∃ C ≥ 1, ∀ Q : ℕ, ∃ K ≥ 1, ∃ D : ℕ, ∀ B : ℕ, ∃ K' : ℕ,
    ∀ n ≥ K', ∀ ℓ F, 1 ≤ ℓ → IsPatch (2 ^ n) Q ℓ F → ∃ (s : ℕ) (τ : Fin s → Term), s ≤ 2 ^ (C * n) ∧
      (∀ i, Drawn (2 ^ n) (2 ^ (C * n)) (τ i).k ℓ (τ i).N ∧ (τ i).k ≤ K ∧ (τ i).k ≤ C * ℓ + K * (τ i).error.toNat ∧
        (τ i).j ≤ K' * n ∧ |(τ i).ν| ≤ K' * n) ∧
      ∀ ys, Below (2 ^ n) ℓ ys → Digits τ ys (F ys) (2 ^ (B * n)) (2 ^ (D * n)) := by
  obtain ⟨C, hC1, hC⟩ := hT hX
  refine ⟨C, hC1, fun Q => ?_⟩
  obtain ⟨K, hK⟩ := hC Q
  refine ⟨C * Q + K + 1, by omega, C + K + C * (2 * (C * Q + K + 1)), fun B => ?_⟩
  obtain ⟨K', hK'⟩ := hK B
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hK'
  refine ⟨K' + K + n₀, fun n hn ℓ F hℓ hF => ?_⟩
  obtain ⟨s, τ, hs, hτ, hy⟩ := hn₀ n (by omega) ℓ F hℓ hF
  have hQ : C * ℓ ≤ C * Q := by obtain ⟨q, _, _, h, -⟩ := hF; gcongr; omega
  have hk (i) : (τ i).k ≤ C * Q + K + 1 ∧ (τ i).k ≤ C * ℓ + (C * Q + K + 1) * (τ i).error.toNat ∧
      (τ i).ν + (B * n * (τ i).error.toNat : ℕ) ≤ (K * n : ℕ) := by
    have := (hτ i).2.2.2
    have h0 : (0 : ℤ) ≤ K * n := by positivity
    cases e : (τ i).error <;> simp [e] at this ⊢ <;> omega
  refine ⟨s, τ, hs, fun i => ⟨⟨_, (hτ i).1, fun _ _ => rfl⟩, (hk i).1, (hk i).2.1, (hτ i).2.1.trans (by gcongr; omega), ?_⟩,
    fun ys h => ⟨(hy ys h).1, (hy ys h).2, ?_⟩⟩
  · have := (hτ i).2.2.1
    have := (hk i).2.2
    have : ((K' + K + n₀ : ℕ) * n : ℤ) = (K' * n : ℕ) + (K * n : ℕ) + (n₀ * n : ℕ) := by push_cast; ring
    rw [abs_le]; rw [← Nat.cast_mul] at *; omega
  · refine (sum_le_card_nsmul _ _ ((2 : ℝ) ^ (K * n) * (2 ^ (C * n)) ^ (2 * (C * Q + K + 1))) fun i _ => ?_).trans ?_
    · have hN := ((hτ i).1.mono (hk i).1).le_pow Nat.one_le_two_pow
        (h.mono (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hC1)))
      have h2 := zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (hk i).2.2
      rw [zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast, pow_mul] at h2
      calc _ = (2 : ℝ) ^ (τ i).ν * (2 ^ (B * n)) ^ (τ i).error.toNat * (τ i).N ys := by simp [Term.value]; ring
        _ ≤ _ := mul_le_mul h2 (by exact_mod_cast hN) (by positivity) (by positivity)
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      grw [hs]; exact le_of_eq (by push_cast; ring)

lemma card_expand (S : Box ℕ) {m Q : ℕ} (hm : 1 ≤ m) (h : ∀ s, (S.ports s).length ≤ Q) :
    Fintype.card (S.expand m).Tile ≤ Fintype.card S.Tile * m ^ Q := by
  refine (Fintype.card_sigma (α := fun s => List.Vector (Fin m) (S.ports s).length)).trans_le
    (sum_le_card_nsmul _ _ _ fun s _ => ?_)
  simpa using Nat.pow_le_pow_right hm (h s)

lemma sum_map_apply (R : Multiset T) (c : T → Counter) (j : ℕ) : (R.map c).sum j = (R.map fun t => c t j).sum := by
  induction R using Multiset.induction <;> simp [*]

lemma core (hT : TreesClaim) (hCut : CutClaim) (hDraw : DrawClaim) (hX : CrossingBuilt) :
    ∃ C : ℕ, ∀ g : ℕ, ∃ K : ℕ, ∀ (h w r n V : ℕ) (P : CountedTileSet), 1 ≤ h → 1 ≤ r → K * r ^ 2 ≤ n → n ≤ 2 ^ r →
    C * numLegs h w ≤ V → K ≤ V → V ≤ 2 ^ r → P.Fits (numLegs h w) r n → 3 * Fintype.card P.Tile + 2 ≤ 2 ^ n →
    (∀ t, P.count t 2 = -1) → P.start 2 = (g * V : ℕ) →
    ∃ P' : CountedTileSet, P'.Fits (numLegs h w) (r + K) (C * n) ∧ P'.Size h w V ∧
      ∀ x, Agree (2⁻¹ ^ n) (P'.value h w x) (P.value h w x) := by
  obtain ⟨C, hC, H⟩ := exists_digits hT hX
  refine ⟨4 * C + 2, fun g => ?_⟩
  obtain ⟨Q, hQ⟩ := hCut (3 * C * (g + 1))
  obtain ⟨K, hK, D, H⟩ := H Q
  obtain ⟨B, hB⟩ : ∃ B, B = 6 * K * ((D + Q + 2) * g + 2) := ⟨_, rfl⟩
  obtain ⟨K', H⟩ := H B
  obtain ⟨G, hG⟩ : ∃ G, G = K' + K' + 5 * Q + 3 * K + K * Q + 4 := ⟨_, rfl⟩
  refine ⟨G, fun h w r n V P hh hr hrn hnr hbV hKV hVr hP hcard h2 hstart => ?_⟩
  have hGn : G ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans hrn
  have hwb : w * h + 1 ≤ numLegs h w := by unfold numLegs; nlinarith only [Nat.one_le_pow 3 h hh, Nat.zero_le (h * w)]
  have hb : 1 ≤ numLegs h w := by omega
  have hbV' : numLegs h w ≤ V := (Nat.le_mul_of_pos_left _ (by omega)).trans hbV
  obtain ⟨S, parts, F, good, tight, cardS, hs, hcut, hval⟩ := hQ P _ _ _ (univ.image P.count) hb hP.good hP.deg
    (fun t => mem_image_of_mem _ (mem_univ t)) hcard
  replace cardS : Fintype.card S.Tile ≤ 2 ^ n := by
    have a1 := card_counts hP
    have a2 : 2 ^ r ≤ 2 ^ ((r + 2) * r) := Nat.pow_le_pow_right two_pos (by nlinarith only)
    calc _ ≤ (2 ^ ((r + 2) * r + 2)) ^ Q := cardS.trans (Nat.pow_le_pow_left (by rw [pow_add]; omega) _)
      _ ≤ _ := by
        rw [← pow_mul]; refine Nat.pow_le_pow_right two_pos (le_trans ?_ hrn)
        grw [show (r + 2) * r + 2 ≤ 5 * r ^ 2 by nlinarith only [hr], ← show 5 * Q ≤ G by omega]; exact le_of_eq (by ring)
  choose s τ hns hτ hdig using fun a => H n (by omega) _ (F a) (hs a).2.2.2.1 (hs a).2.2.2.2
  choose N hN eN using fun a i => (hτ a i).1
  obtain ⟨P', c, good', tight', card', hc, hdec, hval'⟩ := hDraw S _ _ (2 ^ n) (2 ^ (C * n)) K (Σ a, Fin (s a)) Sigma.fst
    (fun t => tagCount (τ t.1 t.2) (parts t.1).sum) (fun t => (τ t.1 t.2).k) (fun t => N t.1 t.2) hb (by omega)
    (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hC)) good tight fun t => ⟨(hτ _ _).2.1, hN _ _⟩
  clear hQ H hDraw hCut
  have hparts (a) : (parts a).sum 2 = -(parts a).card ∧ (∀ j, |(parts a).sum j| ≤ (parts a).card * 2 ^ r) ∧
      ∀ j, r ≤ j → (parts a).sum j = 0 := by
    have := (hs a).2.2.1
    generalize parts a = R at this
    induction R using Multiset.induction with
    | empty => simp
    | cons d R ih =>
      rw [Multiset.forall_mem_cons] at this
      obtain ⟨t, -, rfl⟩ := mem_image.1 this.1
      obtain ⟨i1, i2, i3⟩ := ih this.2
      refine ⟨by simp [i1, h2], fun j => ?_, fun j hj => by simp [i3 j hj, hP.count_zero t j hj]⟩
      rw [Multiset.sum_cons, Multiset.card_cons]; push_cast
      exact (abs_add_le _ _).trans (by linarith only [i2 j, hP.count_le t j])
  obtain ⟨E, hE1, hE2⟩ : ∃ E, 3 * K * E ≤ V ∧ V ≤ 6 * K * E := by
    refine ⟨V / (3 * K), Nat.mul_div_le _ _, ?_⟩
    have : 0 < V / (3 * K) := Nat.div_pos (by omega) (by omega)
    nlinarith only [this, Nat.lt_mul_div_succ V (show 0 < 3 * K by omega), Nat.zero_le K]
  have hpow : G * 2 ^ r ≤ 2 ^ (r + G) := by rw [pow_add, mul_comm]; gcongr; exact Nat.lt_two_pow_self.le
  have hpow' : (Q * 2 ^ r + K' * n + K' * n + 2 ^ r : ℤ) ≤ 2 ^ (r + G) := by
    norm_cast; grw [← hpow, hnr, ← show Q + K' + K' + 1 ≤ G by omega]; exact le_of_eq (by ring)
  have p1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ one_le_two
  have p2 : (0 : ℤ) ≤ Q * 2 ^ r := by positivity
  have p3 : (0 : ℤ) ≤ K' * n := by positivity
  refine ⟨⟨P', c, push 0 0 (P.start 0) E P.start⟩, ⟨fun x R hR => ⟨(good' x R hR).1.trans (le_trans ?_ hpow),
    (good' x R hR).2⟩, tight', fun t => (hc t).1, card'.trans ?_, fun t => ?_, ?_, fun t j hj => ?_,
    fun j hj => push_eq_zero hP.start_zero j (by omega)⟩, fun x p hp h0 => ?_, fun x => ?_⟩
  · rw [← mul_assoc]; gcongr; omega
  · have : Fintype.card (Σ a, Fin (s a)) ≤ Fintype.card S.Tile * 2 ^ (C * n) :=
      Fintype.card_sigma.trans_le (sum_le_card_nsmul _ _ _ fun a _ => by simpa using hns a)
    grw [this, cardS, show K ≤ 2 ^ n from le_trans (by omega) Nat.lt_two_pow_self.le]; exact le_of_eq (by ring)
  · obtain e | ⟨⟨a, i⟩, e⟩ := (hc t).2 <;> simp only [e]
    · simp
    have b1 (j) : |(parts a).sum j| ≤ Q * 2 ^ r := ((hparts a).2.1 j).trans (by gcongr; exact (hs a).2.1)
    obtain ⟨-, -, -, b2, b3⟩ := hτ a i
    have b4 := b1 0
    have b5 := (τ a i).neg.toNat_le
    have b6 := (τ a i).error.toNat_le
    zify at b2
    apply push_le b1 <;> (clear * - b2 b3 b4 b5 b6 p1 p2 p3 hpow'; simp only [Int.abs_eq_natAbs] at *; omega)
  · have b4 := hP.start_le 0
    have b5 : E ≤ 2 ^ r := (Nat.le_mul_of_pos_left _ (by omega)).trans (hE1.trans hVr)
    zify at b5
    apply push_le hP.start_le <;> (clear * - b4 b5 p1 p2 p3 hpow'; simp only [Int.abs_eq_natAbs] at *; omega)
  · obtain e | ⟨⟨a, i⟩, e⟩ := (hc t).2 <;> simp only [e]
    exacts [rfl, push_eq_zero (hparts a).2.2 j (by omega)]
  ·
    have key (i) : (3 * (g + 1) * (p.2 i).card + 3 * (g + 1) * K * CountedTileSet.diagramCounter _ (p.2 i) 3 + CountedTileSet.diagramCounter _ (p.2 i) 6 : ℤ) ≤
        3 * (g + 1) * V := by
      obtain ⟨R, hR, e, hk⟩ := hdec _ _ (hp i)
      have c1 := hcut _ hR
      have c2 : ((R.map fun t => (τ t.1 t.2).k).sum : ℕ) + K * (R.map fun t => tagCount (τ t.1 t.2) (parts t.1).sum).sum 3 ≤
          C * (((R.map Sigma.fst).map fun s => (S.ports s).length).sum : ℕ) ∧
          (R.map fun t => tagCount (τ t.1 t.2) (parts t.1).sum).sum 6 =
            -(((R.map Sigma.fst).map fun s => (parts s).card).sum : ℕ) := by
        clear hR e hk c1
        induction R using Multiset.induction with
        | empty => simp
        | cons t R ih =>
          have a1 := (hτ t.1 t.2).2.2.1
          have a2 : tagCount (τ t.1 t.2) (parts t.1).sum 3 = -(τ t.1 t.2).error.toNat := rfl
          have a3 : tagCount (τ t.1 t.2) (parts t.1).sum 6 = _ := (hparts t.1).1
          zify at a1
          simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, a2, a3, Nat.cast_add]
          constructor <;> linarith only [a1, ih.1, ih.2]
      change _ + _ * (E + ((p.2 i).map c).sum 3) + (P.start 2 + ((p.2 i).map c).sum 6) ≤ (_ : ℤ)
      rw [e, c2.2, hstart]
      replace c2 := c2.1
      generalize ((R.map Sigma.fst).map fun s => (S.ports s).length).sum = X at c1 c2
      generalize ((R.map Sigma.fst).map fun s => (parts s).card).sum = Y at c1
      generalize (R.map fun t => (τ t.1 t.2).k).sum = Z at hk c2
      have c3 : 3 * C * numLegs h w ≤ V := le_trans (by gcongr; omega) hbV
      zify at c1 c3 hk hE1
      push_cast
      linear_combination c1 + (g + 1 : ℤ) * (3 * hk + 3 * c2 + c3 + hE1) + Int.natCast_nonneg V
    have k1 := sum_le_sum fun i (_ : i ∈ univ) => key i
    have k2 := h0 3
    have k3 := h0 6
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_apply,
      Pi.zero_apply] at k1 k2 k3
    zify
    refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < 3 * (g + 1) by positivity)
    push_cast at k1
    linear_combination k1 + (3 * (g + 1) * K : ℤ) * k2 + k3
  · have fin (y) : ((S.expand (2 ^ n)).diagrams (legWords (numLegs h w) y)).Finite :=
      (finite_card_le (Q * 2 ^ r)).subset fun R hR => (Multiset.card_map ..).symm.trans_le (good _ (expand_diagram hR)).1
    have below (t : (S.expand (2 ^ n)).Tile) : Below (2 ^ n) (S.ports t.1).length (t.2.1.map Fin.val) := by simp [Below]
    have := agree_frame fin (fun t => τ t.1) (fun t => t.2.1.map Fin.val) _ (fun t => (parts t.1).sum)
      (A := n + n * Q) (U := 2 ^ h * (g * V)) (fun t => hdig _ _ (below t)) ?_ (2 ^ h • P.start) ?_ (2 ^ h * E) n ?_ x
    · rw [value_eq hP.good, value_eq (P := ⟨P', c, _⟩) good']
      convert this using 2
      · rw [smul_push]; simp
      · refine sum_congr rfl fun y _ => prod_congr rfl fun i _ => (hval' _).trans
          (congrArg ((S.expand (2 ^ n)).total _) (funext fun t => ?_))
        dsimp only
        rw [Fintype.sum_sigma, sum_eq_single_of_mem t.1 (mem_univ _) fun a _ ha => by simp [ha]]
        simp only [↓reduceIte, eN _ _ _ (below t)]
      · exact sum_congr rfl fun y _ => prod_congr rfl fun i _ => hval _
    · grw [card_expand S (Q := Q) Nat.one_le_two_pow fun a => by obtain ⟨q, _, _, h, -⟩ := (hs a).2.2.2.2; omega, cardS]
      exact le_of_eq (by ring)
    · intro R hR
      have a1 : (R.map fun t => (parts t.1).sum).sum 2 ≤ -R.card := by
        clear hR
        induction R using Multiset.induction with
        | empty => simp
        | cons t R ih =>
          have := Multiset.card_pos.2 (hs t.1).1
          simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, (hparts _).1, Multiset.card_cons]; omega
      have a2 : 0 ≤ 2 ^ h • P.start 2 + (R.map fun t => (parts t.1).sum).sum 2 := hR 2
      rw [hstart, nsmul_eq_mul, ← Nat.cast_mul] at a2
      omega
    · have n1 : 1 ≤ n := by omega
      calc _ ≤ (D * n + (n + n * Q) + n) * (2 ^ h * (g * V)) + n * V * 2 ^ h + n * (2 ^ h * V) := by
            gcongr (_ + ?_) * _ + ?_ * _ + ?_
            · exact (hwb.trans hbV').trans (Nat.le_mul_of_pos_left _ n1)
            · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) (by omega))
        _ = ((D + Q + 2) * g + 2) * n * 2 ^ h * V := by ring
        _ ≤ _ := by grw [hE2, hB]; exact le_of_eq (by ring)

theorem roundClaim (hT : TreesClaim) (hCut : CutClaim) (hDraw : DrawClaim) (hX : CrossingBuilt) : RoundClaim := by
  obtain ⟨C, H⟩ := core hT hCut hDraw hX
  refine ⟨C * 2, fun g => ?_⟩
  obtain ⟨K, H⟩ := H g
  refine ⟨2 * K + g + 4, fun h w r n V P hh hr hrn hnr hb hKV hV hP hs => ?_⟩
  have hn : r ≤ n := (Nat.le_self_pow three_ne_zero r).trans hrn
  obtain ⟨P₁, h1, h2, h3, h4⟩ := exists_sized (fits_mono hP (Nat.le_add_left r g) le_rfl) hs
    (by rw [pow_add]; gcongr; exact Nat.lt_two_pow_self.le)
  have a1 : 2 ^ (r + 1) ≤ 2 ^ (g + r + 4) := Nat.pow_le_pow_right two_pos (by omega)
  have a2 : 2 ^ (n + 3) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at a2
  have a3 := h1.card
  have a4 := n.one_le_two_pow
  obtain ⟨P', hP', hs', hv⟩ := H h w (g + r + 4) (2 * n) V P₁ hh (by omega)
    (by grw [show g + r + 4 ≤ 2 * r by omega, ← hrn]
        nlinarith only [Nat.mul_le_mul_right (r ^ 2) (show 2 * K ≤ r by omega)])
    (by omega) (le_trans (by gcongr; omega) hb) (by omega) (by omega) (fits_mono h1 le_rfl (by omega)) (by omega) h2 h3
  exact ⟨P', fits_mono hP' (by omega) (mul_assoc ..).ge, hs', fun x =>
    (h4 x ▸ hv x).mono (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))⟩

end GaussianFoundations.Seed.Round
end
end

-- PlanarCrossing/Compression/Main.lean
section
open Classical Finset Filter

namespace GaussianFoundations.Seed.Round

lemma size_mono {P : CountedTileSet} {h w V V' : ℕ} (hP : P.Size h w V) (hV : V ≤ V') : P.Size h w V' :=
  fun x p hp h0 => (hP x p hp h0).trans (by gcongr)

lemma size_of_fits {P : CountedTileSet} {h w r n : ℕ} (hP : P.Fits (numLegs h w) r n) : P.Size h w (2 ^ r) := fun x p hp _ =>
  (sum_le_card_nsmul _ _ _ fun i _ => (hP.good _ _ (hp i)).1).trans (by simp)

lemma eventually_le_two_pow (K k : ℕ) : ∀ᶠ t : ℕ in atTop, (K * t) ^ k ≤ 2 ^ t := by
  filter_upwards [((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k one_lt_two).const_mul_left (K ^ k : ℝ)).eventuallyLE]
    with t ht
  simp only [norm_mul, norm_pow, Real.norm_natCast, Real.norm_ofNat, ← mul_pow] at ht
  exact_mod_cast ht

theorem compress (H : RoundClaim) (K : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ (h w n : ℕ) (P : CountedTileSet), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h →
    numLegs h w ≤ 2 ^ (K * t) → P.Fits (numLegs h w) (K * t) n →
    ∃ P' : CountedTileSet, P'.Fits (numLegs h w) h (2 ^ t * n) ∧ P'.Size h w (h * numLegs h w) ∧
      ∀ x, Agree (1 / 10) (P'.value h w x) (P.value h w x) := by
  obtain ⟨C, H⟩ := H
  obtain ⟨c, c1, hc⟩ : ∃ c, 0 < c ∧ C ≤ 2 ^ c := ⟨C + 1, by omega, C.le_succ.trans Nat.lt_two_pow_self.le⟩
  obtain ⟨G, H⟩ := H (2 ^ (2 * K * c))
  filter_upwards [eventually_ge_atTop (c + C + G + 1), eventually_le_two_pow (3 * K + 5 + G) 3,
    eventually_le_two_pow 10 1] with t ht h3 h10 h w n P hh hn hnh hb hP
  have h16 : h = 2 ^ (4 * t) := by rw [hh, pow_mul]; rfl
  have htn : t ≤ n := Nat.lt_two_pow_self.le.trans hn
  have b1 : 1 ≤ numLegs h w := (Nat.one_le_pow 3 h (by omega)).trans (Nat.le_add_right ..)
  have hV : h ≤ h * numLegs h w := Nat.le_mul_of_pos_right _ b1
  obtain ⟨ρ, ρ1, ρ2⟩ : ∃ ρ, c * ρ ≤ t ∧ t ≤ 2 * c * ρ := by
    refine ⟨t / c, Nat.mul_div_le _ _, ?_⟩
    nlinarith only [Nat.div_pos (show c ≤ t by omega) c1, Nat.lt_mul_div_succ t c1, c1]
  have ρt : ρ ≤ t := (Nat.le_mul_of_pos_left _ c1).trans ρ1
  have key (i : ℕ) : ∀ j, i + j = ρ → ∃ P' : CountedTileSet, P'.Fits (numLegs h w) ((3 * K + 5) * t + G * i) (2 ^ (c * i) * n) ∧
      P'.Size h w ((2 ^ (2 * K * c)) ^ j * (h * numLegs h w)) ∧
      ∀ x, Agree (i * 2⁻¹ ^ t) (P'.value h w x) (P.value h w x) := by
    induction i with
    | zero =>
      intro j hj
      obtain rfl : j = ρ := by omega
      refine ⟨P, fits_mono hP (by nlinarith only [Nat.zero_le (K * t), Nat.zero_le t]) (by simp),
        size_mono (size_of_fits hP) (le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))), fun x => by simpa using .refl _⟩
      rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith only [Nat.mul_le_mul_left K ρ2])
    | succ i ih =>
      intro j hj
      obtain ⟨P₁, f1, s1, v1⟩ := ih (j + 1) (by omega)
      rw [pow_succ', mul_assoc _ (_ ^ j)] at s1
      have n1 : n ≤ 2 ^ (c * i) * n := Nat.le_mul_of_pos_left _ (by positivity)
      have ci : c * i ≤ t := le_trans (by gcongr; omega) ρ1
      have cj : c * j ≤ t := le_trans (by gcongr; omega) ρ1
      obtain ⟨P₂, f2, s2, v2⟩ := H h w _ _ _ P₁ (by omega) (by rw [add_mul]; omega)
        (le_trans (by rw [add_mul _ G]; gcongr; omega) (h3.trans (hn.trans n1)))
        (by grw [hnh, h16, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by rw [add_mul]; omega))
        (le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left (h * numLegs h w) (by positivity)))
        (le_trans (by omega) (Nat.le_mul_of_pos_left (h * numLegs h w) (by positivity)))
        (by grw [hb, h16, ← pow_mul, ← pow_add, ← pow_add]
            exact Nat.pow_le_pow_right two_pos (by nlinarith only [Nat.mul_le_mul_left K cj, Nat.zero_le (G * i), Nat.zero_le t]))
        f1 s1
      refine ⟨P₂, fits_mono f2 (le_of_eq (by ring)) (by grw [hc]; exact le_of_eq (by ring)), s2, fun x =>
        ((v2 x).trans (v1 x)).mono ?_⟩
      push_cast
      linarith only [pow_le_pow_of_le_one (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (htn.trans n1)]
  obtain ⟨P', f, s, v⟩ := key ρ 0 rfl
  refine ⟨P', fits_mono f ?_ (by gcongr), by simpa using s, fun x => (v x).mono ?_⟩
  · grw [ρt, ← add_mul]; exact (Nat.le_self_pow three_ne_zero _).trans (by omega)
  · rw [inv_pow, mul_inv_le_iff₀ (by positivity)]
    linarith only [show (10 * ρ : ℝ) ≤ 2 ^ t by norm_cast; rw [pow_one] at h10; omega]

end GaussianFoundations.Seed.Round
end

-- PlanarCrossing/Compression/Diagonal.lean
section
open Classical Finset Filter

namespace GaussianFoundations.Seed.Round

variable {h n K K' V : ℕ}

lemma fast_mono {f} (H : Fast h n K f) (hK : K ≤ K') : Fast h n K' f := fun L hL h2 =>
  have := Nat.pow_le_pow_right (n := L) (by omega) hK
  ⟨fun v => ((H L hL h2).1 v).trans_le (Nat.pow_le_pow_right two_pos this),
    fun j => ((H L hL h2).2 j).imp fun _ h => ⟨h.1, h.2.1.trans this, h.2.2⟩⟩

lemma system_mono {S : GaloisData} (H : S.Fits h n K V) (hh : 0 < h) (hK : K ≤ K') : S.Fits h n K' V :=
  have R {R : Report} {dom} (H : R.Fits h n K V dom) : R.Fits h n K' V dom :=
    ⟨fast_mono H.1 hK, fast_mono H.2 hK, fast_mono H.3 hK, fast_mono H.4 hK, fast_mono H.5 hK, H.6, H.7, H.8⟩
  ⟨fast_mono H.1 hK, fast_mono H.2 hK, R H.3, R H.4, fun a ha =>
    ⟨(H.5 a ha).1.trans_le (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right hh hK)), (H.5 a ha).2⟩⟩

theorem exists_small_agreeing_with_system (hR : RoundClaim) (hM : MachineClaim) (hS : SortClaim) (hP : PackClaim) (K B : ℕ) :
    ∃ K' ≥ 1, ∀ᶠ t : ℕ in atTop, ∀ (h n : ℕ) (S : GaloisData) (half : Bool), h = 16 ^ t → 2 ^ t ≤ n → K' * n ≤ h →
      S.Fits h n K (h ^ B) → ∃ P : CountedTileSet, P.Fits (numLegs h (h ^ (B + 12))) h (2 ^ t * (K' * n)) ∧
        P.Size h (h ^ (B + 12)) (h ^ (B + 15)) ∧
        ∀ x, S.Small h (h ^ B) x → Agree (1 / 5) (P.value h (h ^ (B + 12)) x) (S.value h x + half.toNat / 2) := by
  obtain ⟨K₁, H₁⟩ := hP (K + B)
  obtain ⟨K₂, H₂⟩ := hS (K₁ + (B + 1))
  obtain ⟨K₃, H₃⟩ := hM (K₂ + (B + 12))
  refine ⟨K₃ + 1, by omega, ?_⟩
  filter_upwards [H₁, H₂, H₃, compress hR (K₃ + 4 * (B + 14)), eventually_ge_atTop 1]
    with t H₁ H₂ H₃ H₄ ht h n S half hh hn hnh hS
  have h16 : 16 ≤ h := hh ▸ Nat.le_self_pow (by omega) 16
  have h0 : 0 < h := by omega
  have n1 : n ≤ (K₃ + 1) * n := Nat.le_mul_of_pos_left _ (by omega)
  have G {M : Guess} {K K'} (H : M.Fits h n K) (hK : K ≤ K') : M.Fits h n K' :=
    have := Nat.pow_le_pow_right h0 hK
    ⟨H.1.trans this, fun a => (H.2 a).trans this, fast_mono H.3 hK, fast_mono H.4 hK⟩
  have legs : numLegs h (h ^ (B + 12)) ≤ h ^ (B + 14) := by
    have := Nat.pow_le_pow_right h0 (show 3 ≤ B + 13 by omega)
    rw [numLegs, mul_assoc, ← pow_succ', pow_succ h (B + 13)]
    nlinarith only [this, h16, Nat.zero_le (h ^ (B + 13))]
  obtain ⟨M₁, f1, v1⟩ := H₁ h n B S hh hn (by omega) (by omega) (system_mono hS h0 (by omega))
  obtain ⟨M₂, f2, v2⟩ := H₂ h n (B + 1) M₁ hh hn (by omega) (by omega)
    ⟨G f1.1 (by omega), fast_mono f1.2 (by omega), fast_mono f1.3 (by omega), fast_mono f1.4 (by omega), f1.5, f1.6⟩
  obtain ⟨P₃, f3, v3⟩ := H₃ h n (h ^ (B + 1 + 10)) (h ^ (B + 12)) M₂ half hh hn (by omega)
    (Nat.pow_lt_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right h0 (by omega))
    ⟨G f2.1 (by omega), fast_mono f2.2 (by omega)⟩
  obtain ⟨P, f4, s4, v4⟩ := H₄ h (h ^ (B + 12)) ((K₃ + 1) * n) P₃ hh (by omega) hnh
    (legs.trans (by
      rw [hh, show 16 = 2 ^ 4 from rfl, ← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by nlinarith only [Nat.zero_le (K₃ * t)])))
    (fits_mono f3 (by gcongr; omega) (by gcongr; omega))
  refine ⟨P, f4, size_mono s4 (by grw [legs, ← pow_succ']), fun x hx => ?_⟩
  have := v4 x
  rw [v3, v2] at this
  exact (this.trans ((v1 x hx).add (.refl _))).mono (by norm_num)

theorem claim_of (hR : CrossingBuilt → RoundClaim) (hM : MachineClaim) (hS : SortClaim) (hP : PackClaim)
    (hU : UniversalClaim) (hN : NarrowClaim) : Claim := by
  intro hX
  obtain ⟨C, hU⟩ := hU
  obtain ⟨B, K, hN⟩ := hN (C + 30)
  obtain ⟨K', hU⟩ := hU (B + 15)
  obtain ⟨A₁, a1, H₁⟩ := exists_small_agreeing_with_system (hR hX) hM hS hP K' (B + 15 + C)
  obtain ⟨A₂, a2, H₂⟩ := exists_small_agreeing_with_system (hR hX) hM hS hP K B
  obtain ⟨t, hU, hN, H₁, H₂, ht⟩ := (hU.and (hN.and (H₁.and (H₂.and (eventually_ge_atTop (A₁ * A₂)))))).exists
  obtain ⟨h, hh⟩ : ∃ h, h = 16 ^ t := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have n1 := Nat.le_mul_of_pos_left (2 ^ t) a1
  have n2 := Nat.le_mul_of_pos_left (A₁ * 2 ^ t) t.two_pow_pos
  have n3 := Nat.le_mul_of_pos_left (2 ^ t * (A₁ * 2 ^ t)) a2
  have n4 := Nat.le_mul_of_pos_left (A₂ * (2 ^ t * (A₁ * 2 ^ t))) t.two_pow_pos
  have n5 : 2 ^ t * (A₂ * (2 ^ t * (A₁ * 2 ^ t))) ≤ h :=
    calc _ = A₁ * A₂ * (2 ^ t) ^ 3 := by ring
      _ ≤ _ := by grw [ht.trans Nat.lt_two_pow_self.le, ← pow_succ', pow_right_comm, hh]; rfl
  obtain ⟨U, fU, hU⟩ := hU h (h ^ (B + 12)) hh (Nat.pow_le_pow_right h0 (by omega))
  obtain ⟨P₁, f1, s1, v1⟩ := H₁ h _ U true hh le_rfl (by omega) fU
  obtain ⟨S, fS, vS⟩ := hN h _ _ P₁ hh (by omega) (by omega) (Nat.pow_le_pow_right h0 (by omega)) f1
    (size_mono s1 (Nat.pow_le_pow_right h0 (by omega)))
  obtain ⟨P₂, f2, s2, v2⟩ := H₂ h _ S false hh (by omega) (by omega) fS
  obtain ⟨x, hx, e⟩ := hU P₂ (fits_mono f2 le_rfl n5) s2
  obtain ⟨z, hz⟩ := v1 x hx
  obtain ⟨z', hz'⟩ := v2 x (vS x).1
  rw [(vS x).2, ← e] at hz'
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, abs_le] at hz hz'
  have b1 : (z + z' : ℝ) < 0 := by linarith only [hz.1, hz'.1]
  have b2 : (0 : ℝ) < z + z' + 1 := by linarith only [hz.2, hz'.2]
  norm_cast at b1 b2
  omega

end GaussianFoundations.Seed.Round
end

-- PlanarCrossing/Circuit/Grid.lean
section
open Classical

namespace GaussianFoundations.Seed.Circ

variable {Ω ι : Type} {n : ℕ} {inp : Set (Ω → Bool)} {l : List (Ω → Bool)}

lemma circuit_scopes (h : Circuit n inp l) : ∃ Ss : Finset (Finset (Ω → Bool)), Ss.card ≤ l.length ∧
    (∀ S ∈ Ss, S.card ≤ n + 1 ∧ ∀ g ∈ S, g ∈ l) ∧ ∀ (z : (Ω → Bool) → Bool) ω, (∀ S ∈ Ss, ∃ ω', ∀ g ∈ S, z g = g ω') →
      (∀ g ∈ inp, ∀ ω', z g = g ω' → z g = g ω) → ∀ g ∈ l, z g = g ω := by
  induction h with
  | nil => exact ⟨∅, by simp⟩
  | @input f l hf _ ih =>
    obtain ⟨Ss, h1, h2, h3⟩ := ih
    refine ⟨insert {f} Ss, (Finset.card_insert_le _ _).trans (by simpa), ?_, fun z ω hS hi => ?_⟩
    · exact (Finset.forall_mem_insert _ _ _).2 ⟨by simp, fun S hS => ⟨(h2 S hS).1, fun g hg => .tail _ ((h2 S hS).2 g hg)⟩⟩
    · obtain ⟨⟨ω', e⟩, hS⟩ := (Finset.forall_mem_insert _ _ _).1 hS
      exact List.forall_mem_cons.2 ⟨hi f hf ω' (e f (by simp)), h3 z ω hS hi⟩
  | @gate f l args ha hn hf _ ih =>
    obtain ⟨Ss, h1, h2, h3⟩ := ih
    refine ⟨insert (f :: args).toFinset Ss, (Finset.card_insert_le _ _).trans (by simpa), ?_, fun z ω hS hi => ?_⟩
    · exact (Finset.forall_mem_insert _ _ _).2 ⟨⟨(List.toFinset_card_le _).trans (by simpa),
        fun g hg => List.cons_subset_cons f ha (List.mem_toFinset.1 hg)⟩,
        fun S hS => ⟨(h2 S hS).1, fun g hg => .tail _ ((h2 S hS).2 g hg)⟩⟩
    · obtain ⟨⟨ω', e⟩, hS⟩ := (Finset.forall_mem_insert _ _ _).1 hS
      exact List.forall_mem_cons.2 ⟨(e f (by simp)).trans (hf _ _ fun g hg =>
        (e g (by simp [hg])).symm.trans (h3 z ω hS hi g (ha hg))), h3 z ω hS hi⟩

lemma circuit_plane [Fintype ι] (h : Circuit n inp l) {f} (hf : f ∈ l) (bt : ι → Ω → Bool)
    (hb : Function.Bijective fun ω i => bt i ω) (hi : ∀ g ∈ inp, (∃ i, g = bt i) ∨ ∀ ω, g ω = false) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (leg : Fin ℓ → ι) : ∃ F, Plane (2 ^ (n + 3)) (4 * (ℓ + Fintype.card ι + l.length + 2) ^ 2) ℓ F ∧ ∀ x : ℕ → Bool,
      F ((List.range ℓ).map fun k => (x k).toNat) = Nat.card {ω // f ω = true ∧ ∀ k, bt (leg k) ω = x k} := by
  obtain ⟨Ss, h1, h2, h3⟩ := circuit_scopes h
  let V := Finset.univ.image bt ∪ l.toFinset
  have hV : V.card ≤ Fintype.card ι + l.length :=
    (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (List.toFinset_card_le _))
  have mem (g) : g ∈ V ↔ (∃ i, bt i = g) ∨ g ∈ l := by simp [V]
  obtain ⟨nm, idx, n1, n2, n3⟩ : ∃ (nm : Fin V.card → Ω → Bool) (idx : (Ω → Bool) → Fin V.card), (∀ i, nm i ∈ V) ∧
      (∀ i, idx (nm i) = i) ∧ ∀ g ∈ V, nm (idx g) = g :=
    ⟨fun i => (V.equivFin.symm i).1, fun g => V.equivFin (if h : g ∈ V then ⟨g, h⟩ else ⟨f, (mem f).2 (.inr hf)⟩),
      by simp, by simp, by simp +contextual⟩
  have nl (g) (hg : g ∈ l) := n3 g ((mem g).2 (.inr hg))
  have nb (i) := n3 (bt i) ((mem _).2 (.inl ⟨i, rfl⟩))
  let test (c : Option (Ss ⊕ Fin ℓ)) (a : Fin ℓ ⊕ Fin V.card → ℕ) : Prop := match c with
    | none => a (.inr (idx f)) = 1
    | some (.inl S) => ∃ ω, ∀ g ∈ S.1, a (.inr (idx g)) = (g ω).toNat
    | some (.inr k) => a (.inr (idx (bt (leg k)))) = a (.inl k)
  have dep : ∀ c, ∃ S : Finset (Fin ℓ ⊕ Fin V.card), S.card ≤ n + 1 + 1 ∧ DependsOn (test c) S := by
    rintro (_ | S | k)
    · exact ⟨{.inr (idx f)}, by simp, fun a b e => by simp only [test, e (.inr (idx f)) (by simp)]⟩
    · refine ⟨S.1.image fun g => .inr (idx g), Finset.card_image_le.trans ((h2 _ S.2).1.trans (by simp)), fun a b e => ?_⟩
      exact propext (exists_congr fun ω => forall₂_congr fun g hg => by rw [e _ (Finset.mem_image_of_mem _ hg)])
    · exact ⟨{.inr (idx (bt (leg k))), .inl k}, by simp, fun a b e => by
        simp only [test, e (.inl k) (by simp), e (.inr (idx (bt (leg k)))) (by simp)]⟩
  obtain ⟨F, hF, e⟩ := gridClaim 2 ℓ V.card _ (n + 1 + 1) (fun c => test ((Fintype.equivFin _).symm c)) (by simp) hℓ
    fun c => dep _
  refine ⟨F, hF.mono ?_, fun x => ?_⟩
  · rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (by simp; omega)
  rw [e _ ⟨by simp, List.forall_mem_map.2 fun k _ => Bool.toNat_lt _⟩]
  have fa (a) : (∀ c, test ((Fintype.equivFin _).symm c) a) ↔ ∀ c, test c a :=
    (Fintype.equivFin _).symm.forall_congr_right (q := (test · a))
  simp only [fa]
  symm
  refine Nat.card_eq_of_bijective (fun ω => ⟨fun i => ⟨(nm i ω.1).toNat, Bool.toNat_lt _⟩, ?_⟩) ⟨?_, ?_⟩
  · rintro (_ | S | k)
    · simp [test, assign, nl f hf, ω.2.1]
    · exact ⟨ω.1, fun g hg => by simp [assign, nl g ((h2 _ S.2).2 g hg)]⟩
    · simp [test, assign, nb, ω.2.2]
  · refine fun ω ω' e => Subtype.ext (hb.1 (funext fun i => ?_))
    simpa [nb] using congrArg (fun z => decide ((z.1 (idx (bt i))).1 = 1)) e
  · rintro ⟨z, hz⟩
    obtain ⟨Z, hZ⟩ : ∃ Z : (Ω → Bool) → Bool, ∀ g b, (z (idx g)).1 = Bool.toNat b ↔ Z g = b :=
      ⟨fun g => z (idx g) = 1, fun g => by dsimp only; generalize z (idx g) = u; revert u; decide⟩
    obtain ⟨ω, hω⟩ := hb.2 fun i => Z (bt i)
    have hω (i) : Z (bt i) = bt i ω := (congrFun hω i).symm
    have key := h3 Z ω (fun S hS => (hz (some (.inl ⟨S, hS⟩))).imp fun ω' e g hg => (hZ _ _).1 (e g hg))
      fun g hg ω' e => by
        rcases hi g hg with ⟨i, rfl⟩ | h
        · exact hω i
        · rw [e, h, h]
    refine ⟨⟨ω, (key f hf).symm.trans ((hZ f true).1 (hz none)), fun k => (hω _).symm.trans ((hZ _ _).1 ?_)⟩,
      Subtype.ext (funext fun i => Fin.ext ?_)⟩
    · simpa [test, assign] using hz (some (.inr k))
    · have : Z (nm i) = nm i ω := by
        rcases (mem _).1 (n1 i) with ⟨j, e⟩ | h
        · rw [← e, hω]
        · exact key _ h
      simpa only [n2] using ((hZ _ _).2 this).symm

end GaussianFoundations.Seed.Circ
end

-- PlanarCrossing/Circuit/Frame.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Circ

variable (M : Machine) (h w w' : ℕ) (half : Bool)

def Says (X a f : ℕ) : Prop :=
  ∀ r < h, ∀ p < w', (X.testBit (h ^ 3 + 2 * w' * r + p) = true ↔ if p < w then a.testBit p = true else f = 1)

def NodeAcceptsInput (X a f : ℕ) : Prop :=
  (X.testBit (h ^ 3 + 2 * w' * 0 + (2 * w' - 1 - w)) = true ↔ f = 1) ∧ if f = 1 then half = true ∧ a = 0 else
    M.ok (X % 2 ^ h ^ 3) a (∑ r ∈ range h,
      (∑ p ∈ range w, 2 ^ p * (X.testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p))).toNat) * 2 ^ (w * r)) = true

def expo (X a f : ℕ) : ℕ := if f = 1 then if X % 2 ^ h ^ 3 % 2 ^ h = 0 then 1 else 0 else M.share a

def parity (a f : ℕ) : ℕ := if f = 1 then 0 else M.sign a % 2

variable {M h w w' half} {x : ℕ → ℕ}

def legNumber (x : ℕ → ℕ) (y : Setting h w') (i : Fin (2 ^ h)) : ℕ :=
  Nat.ofBits fun k : Fin (numLegs h w') => nodeBits x y i k

lemma legNumber_mod (y : Setting h w') (i) : legNumber x y i % 2 ^ h ^ 3 = input h x i := by
  rw [show input h x i = input h x i % 2 ^ h ^ 3 by simp [input]]
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < h ^ 3
  · simp [legNumber, nodeBits, hk, show k < numLegs h w' from hk.trans_le (Nat.le_add_right _ _)]
  · simp [hk]

lemma ribbon_place {r p : ℕ} (hr : r < h) (hp : p < 2 * w') : h ^ 3 + 2 * w' * r + p < numLegs h w' ∧
    ¬ h ^ 3 + 2 * w' * r + p < h ^ 3 ∧ (h ^ 3 + 2 * w' * r + p - h ^ 3) / (2 * w') = r ∧
    (h ^ 3 + 2 * w' * r + p - h ^ 3) % (2 * w') = p :=
  ⟨by unfold numLegs; nlinarith [Nat.mul_le_mul_left w' (Nat.succ_le_of_lt hr)], by omega,
    (Nat.div_mod_unique (by omega)).2 ⟨by omega, hp⟩⟩

lemma testBit_legNumber_eq_setting (y : Setting h w') (i) {r p : ℕ} (hr : r < h) (hp : p < w') :
    (legNumber x y i).testBit (h ^ 3 + 2 * w' * r + p) = y i ⟨r, hr⟩ ⟨p, hp⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := ribbon_place (w' := w') (p := p) hr (by omega)
  rw [legNumber, Nat.testBit_ofBits_lt _ _ h1]
  simp only [nodeBits, h2, h3, h4, hr, hp, ite_false, dite_true]

lemma legNumber_other (y : Setting h w') (i) {r p : ℕ} (hr : r < h) (hp : p < w') :
    (legNumber x y i).testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p)) = y (neighbour i r) ⟨r, hr⟩ ⟨p, hp⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := ribbon_place (w' := w') (p := 2 * w' - 1 - p) hr (by omega)
  rw [legNumber, Nat.testBit_ofBits_lt _ _ h1]
  simp only [nodeBits, h2, h3, h4, hr, hp, ite_false, dite_true, dite_false, show ¬ 2 * w' - 1 - p < w' by omega,
    show 2 * w' - 1 - (2 * w' - 1 - p) = p by omega]

lemma sum_bits (a w : ℕ) : ∑ p ∈ range w, 2 ^ p * (a.testBit p).toNat = a % 2 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.toNat_testBit]

variable (M h w w' half) in
def nodeWeight (X a f : ℕ) : ℝ :=
  if Says h w w' X a f ∧ NodeAcceptsInput M h w w' half X a f then (-1) ^ parity M a f * 2⁻¹ ^ expo M h X a f else 0

lemma sum_settings (hh : 1 ≤ h) (hw : w < w') (a f : Fin (2 ^ h) → ℕ) :
    ∑ y : Setting h w', ∏ i, nodeWeight M h w w' half (legNumber x y i) (a i) (f i) =
    ∏ i : Fin (2 ^ h), if (f (neighbour i 0) = 1 ↔ f i = 1) then
      if f i = 1 then if half ∧ a i = 0 then if i = 0 then 2⁻¹ else 1 else 0 else
      if M.ok (input h x i) (a i) (∑ r ∈ range h, a (neighbour i r) % 2 ^ w * 2 ^ (w * r)) then M.wt (a i) else 0
    else 0 := by
  let y₀ : Setting h w' := fun i _ p => if p.1 < w then (a i).testBit p else decide (f i = 1)
  have hsays (y : Setting h w') (i) : Says h w w' (legNumber x y i) (a i) (f i) ↔ y i = y₀ i := by
    simp only [Says, funext_iff, Fin.forall_iff]
    refine forall₄_congr fun r hr p hp => ?_
    rw [testBit_legNumber_eq_setting y i hr hp, Bool.eq_iff_iff (b := y₀ i ⟨r, hr⟩ ⟨p, hp⟩)]
    simp only [y₀]; split <;> simp
  rw [Fintype.sum_eq_single y₀]
  swap
  · intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact prod_eq_zero (mem_univ i) (ite_eq_right fun e => hi ((hsays y i).1 e.1))
  refine prod_congr rfl fun i _ => ?_
  have e1 : ∑ r ∈ range h, (∑ p ∈ range w, 2 ^ p *
      ((legNumber x y₀ i).testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p))).toNat) * 2 ^ (w * r) =
      ∑ r ∈ range h, a (neighbour i r) % 2 ^ w * 2 ^ (w * r) := sum_congr rfl fun r hr => by
    rw [← sum_bits]; congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [legNumber_other y₀ i (mem_range.1 hr) ((mem_range.1 hp).trans hw)]; simp [y₀, mem_range.1 hp]
  have e2 : input h x i % 2 ^ h = i := by
    rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow (by simp) h)), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt i.2]
  simp only [nodeWeight, hsays, NodeAcceptsInput, expo, parity, e1, legNumber_mod, e2, legNumber_other y₀ i hh hw, true_and]
  by_cases h1 : f i = 1 <;> by_cases h2 : f (neighbour i 0) = 1 <;>
    simp [y₀, h1, h2, Guess.wt, ← neg_one_pow_eq_pow_mod_two]

lemma sum_nodeWeight (hh : 1 ≤ h) (hw : w < w') :
    ∑ y : Setting h w', ∏ i, ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half (legNumber x y i) a f =
      M.value h w x + half.toNat / 2 := by
  simp only [Fintype.prod_sum]
  rw [sum_comm]
  simp only [sum_comm (s := (univ : Finset (Setting h w'))), sum_settings hh hw]
  rw [Fintype.sum_eq_add 0 1 fun e => by simpa using congrFun e 0]
  · congr 1
    · simp [Machine.value, Fintype.prod_ite_zero]; congr!
    · rw [Fintype.sum_eq_single 0]
      · cases half <;> simp
      · intro a ha
        obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
        exact prod_eq_zero (mem_univ i) (by simp [show a i ≠ 0 from hi])
  intro f hf
  refine sum_eq_zero fun a _ => ?_
  obtain ⟨i, hi⟩ : ∃ i, f (neighbour i 0) ≠ f i := by
    by_contra! H
    have (k) (hk : k < 2 ^ h) : f ⟨k, hk⟩ = f 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [← ih (by omega), ← H ⟨k, _⟩]; simp [neighbour, Nat.mod_eq_of_lt hk]
    rcases (by omega : f 0 = 0 ∨ f 0 = 1) with e | e
    exacts [hf.1 (funext fun i => (this i i.2).trans e), hf.2 (funext fun i => (this i i.2).trans e)]
  exact prod_eq_zero (mem_univ i) (ite_eq_right (by omega))

end GaussianFoundations.Seed.Circ
end
end

-- PlanarCrossing/Circuit/PlaneNetworks.lean
section
open Classical

namespace GaussianFoundations.Seed.Circ

variable {L E : Type} {b : ℕ}

def legOnlyVertex (ls : List L) : List (Port (L ⊕ E)) := ls.map fun l => (.inl l, true)

lemma paired_legOnlyVertex {ls ls' : List L} {n : ℕ} :
    Paired (outerVertex (E := E) ls' ::ₘ .replicate n (legOnlyVertex ls)) ↔ (ls' : Multiset L) = n • (ls : Multiset L) := by
  have e : allPorts (.replicate n (legOnlyVertex (E := E) ls)) = (n • (ls : Multiset L)).map fun l => (.inl l, true) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Multiset.replicate_succ, allPorts_cons, ih, succ_nsmul', Multiset.map_add]; rfl
  have e' : (outerVertex (E := E) ls' : Multiset (Port (L ⊕ E))) = (ls' : Multiset L).map fun l => (.inl l, false) := by simp [outerVertex]
  rw [Paired, allPorts_cons, e, e']
  generalize n • (ls : Multiset L) = A
  generalize (ls' : Multiset L) = B
  refine ⟨fun h => ?_, by rintro rfl; simp [add_comm, Function.comp_def]⟩
  have := congrArg (Multiset.filter fun d => d.2 = true) h
  refine Multiset.map_injective (f := fun l => ((.inl l, true) : Port (L ⊕ E))) (fun _ _ h => by simpa using h) ?_
  simpa [Multiset.filter_map, Function.comp_def] using this

lemma eq_one_of_paired {ls : List L} {n : ℕ} (h : Paired (outerVertex (E := E) ls ::ₘ .replicate n (legOnlyVertex ls))) (hl : ls ≠ []) :
    n = 1 := by
  simpa [hl] using congrArg Multiset.card (paired_legOnlyVertex.1 h)

lemma turns_append {W : Type} {φ : Port W → ZMod 2} {u v : List (Port W)} {a b c} (h : Turns φ a u b)
    (h' : Turns φ b v c) : Turns φ a (u ++ v) c := by
  induction u generalizing a with
  | nil => cases h; exact h'
  | cons d u ih => exact ⟨h.1, ih h.2⟩

def single (b : ℕ) : Box ℕ where
  Edge := Empty
  Tile := Unit
  ports _ := legOnlyVertex (List.range b)
  legs := by simp [legOnlyVertex]

lemma single_map (R : Multiset (single b).Tile) : R.map (single b).ports = .replicate R.card (legOnlyVertex (List.range b)) :=
  Multiset.map_const' ..

lemma isDisc_legOnlyVertex (hb : 1 ≤ b) : IsDisc (E := E) (List.range b) (.replicate 1 (legOnlyVertex (List.range b))) := by
  refine ⟨paired_legOnlyVertex.2 (by simp), ?_, by simp [mem_allPorts, legOnlyVertex], ⟨by simp [legOnlyVertex]; omega, fun c h => ?_⟩, ?_⟩
  · simpa [allPorts, legOnlyVertex] using List.nodup_range.map (f := fun l : ℕ => ((.inl l, true) : Port (ℕ ⊕ E)))
      fun _ _ h => by simpa using h
  · simpa only [mem_allPorts, Multiset.replicate_one, Multiset.mem_singleton, exists_eq_left, forall_eq] using h
  intro f hf
  let S (k : ℕ) := ∑ j ∈ Finset.range k, f (.inl j)
  let φ (d : Port (ℕ ⊕ E)) := d.1.elim (fun k => if d.2 then S k else S (k + 1)) 0
  have h0 : S b = 0 := by rw [← hf.even (legOnlyVertex (List.range b)) (by simp), legOnlyVertex, List.map_map]; rfl
  have key (k) : Turns φ 0 (legOnlyVertex (List.range k)) (S k) ∧ Turns φ (S k) (outerVertex (List.range k)) 0 := by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      simp only [List.range_succ, legOnlyVertex, outerVertex, List.map_append, List.reverse_append]
      exact ⟨turns_append ih.1 ⟨rfl, rfl⟩, rfl, ih.2⟩
  refine ⟨φ, fun d hd => ?_, fun v hv => ⟨0, ?_⟩⟩
  · obtain ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ : (∃ k < b, (Sum.inl k, false) = d) ∨ ∃ k < b, (Sum.inl k, true) = d := by
      simpa [mem_allPorts, legOnlyVertex, outerVertex] using hd
    all_goals simp [φ, S, Finset.sum_range_succ]; grind
  · have := h0 ▸ key b
    rcases (by simpa using hv : v = _ ∨ v = _) with rfl | rfl <;> tauto

lemma single_good (hb : 1 ≤ b) : (single b).Good (List.range b) 1 := fun R hR => by
  have := eq_one_of_paired (single_map R ▸ show Paired _ from hR) (by simp; omega)
  rw [single_map, this]; exact ⟨le_rfl, isDisc_legOnlyVertex hb⟩

lemma single_tight (hb : 1 ≤ b) : (single b).Tight id b := fun ls R hR h => by
  have e := paired_legOnlyVertex.1 (single_map R ▸ show Paired _ from hR)
  rw [List.map_id] at h ⊢
  have := congrArg (Multiset.count 0) e
  rw [Multiset.count_nsmul, Multiset.coe_count, h] at this
  rw [Nat.eq_one_of_mul_eq_one_right this.symm] at e
  simpa using e

lemma single_contraction {A : Type} [CommSemiring A] (hb : 1 ≤ b) (F : (single b).Tile → List ℕ → A) (x : ℕ → Bool) :
    (single b).contraction 2 F b x = F () ((List.range b).map fun k => (x k).toNat) := by
  have len (s) : ((single b).ports s).length = b := (List.length_map _).trans List.length_range
  let t₀ : ((single b).expand 2).Tile :=
    ⟨(), (List.range b).map fun k => ⟨(x k).toNat, Bool.toNat_lt _⟩, (List.length_map _).trans (List.length_range.trans (len _).symm)⟩
  have hp (t : ((single b).expand 2).Tile) : ((single b).expand 2).ports t =
      legOnlyVertex (E := Empty × ℕ) ((List.range b).zip (t.2.1.map Fin.val)) := by
    change List.zipWith addIndex (legOnlyVertex (E := Empty) (List.range b)) _ = _
    rw [legOnlyVertex, legOnlyVertex, List.zipWith_map_left, List.zip, List.map_zipWith]; rfl
  have h0 : ((single b).expand 2).ports t₀ = legOnlyVertex (legWords b x) :=
    (hp t₀).trans (congrArg legOnlyVertex (List.ext_getElem (by simp [t₀, legWords]) (by simp [t₀, legWords])))
  have : ((single b).expand 2).diagrams (legWords b x) = {.replicate 1 t₀} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun R (hR : Paired _) => ?_⟩
    · change Paired _
      rw [Multiset.map_replicate, h0, paired_legOnlyVertex, one_smul]
    have e : R = .replicate R.card t₀ := Multiset.eq_replicate_card.2 fun t ht => by
      have key (l) (hl : l ∈ (List.range b).zip (t.2.1.map Fin.val)) : l ∈ legWords b x := by
        have : (.inl l, false) ∈ allPorts (outerVertex (legWords b x) ::ₘ R.map ((single b).expand 2).ports) := by
          rw [← hR]
          exact Multiset.mem_map.2 ⟨(.inl l, true), mem_allPorts.2 ⟨_, Multiset.mem_cons_of_mem
            (Multiset.mem_map_of_mem _ ht), hp t ▸ List.mem_map_of_mem hl⟩, rfl⟩
        simpa [mem_allPorts, outerVertex, Box.legs] using this
      obtain ⟨⟨⟩, v, hv⟩ := t
      have hv' := hv.trans (len _)
      refine congrArg (Sigma.mk _) (Subtype.ext (List.ext_getElem (by simpa using hv') fun k h1 _ => Fin.ext ?_))
      have hk : k < b := hv' ▸ h1
      have := key (k, (v[k]'h1).1) (List.mem_iff_getElem.2 ⟨k, by simp [hv', hk], by simp⟩)
      simpa [legWords, hk, eq_comm] using this
    generalize R.card = n at e
    rw [e, Multiset.map_replicate, h0] at hR
    rw [e, eq_one_of_paired hR (by simp [legWords]; omega)]
  rw [Box.contraction, Box.total, this, finsum_mem_singleton, Multiset.replicate_one, Multiset.map_singleton,
    Multiset.prod_singleton]
  exact congrArg (F ()) (List.map_map ..)

lemma weight_sum {ι : Type} (s : Finset ι) {c : ι → Counter} (h : ∀ i, 0 ≤ c i) :
    weight (∑ i ∈ s, c i) = ∏ i ∈ s, weight (c i) := by
  induction s using Finset.cons_induction with
  | empty => simp [weight]
  | cons a s ha ih =>
    have := Finset.sum_nonneg (s := s) fun i _ => h i
    rw [Finset.sum_cons, Finset.prod_cons, ← ih, weight, weight, weight, ite_eq_left (h a), ite_eq_left this,
      ite_eq_left (add_nonneg (h a) this), Pi.add_apply, Pi.add_apply, neg_add, zpow_add₀ (by simp), zpow_add₀ (by simp)]
    ring

lemma kit_of_planes (hD : DrawClaim) {Tag : Type} [Fintype Tag] (cnt : Tag → Counter) {N : Tag → List ℕ → ℕ}
    {h w r n m k : ℕ} (hb : 1 ≤ numLegs h w) (hm : 2 ≤ m) (hN : ∀ τ, Plane m k (numLegs h w) (N τ)) (hk : k ≤ 2 ^ r)
    (hn : Fintype.card Tag * k * m ^ 3 ≤ 2 ^ n) (h0 : ∀ τ, 0 ≤ cnt τ) (h1 : ∀ τ j, cnt τ j ≤ 2 ^ r)
    (h2 : ∀ τ j, r ≤ j → cnt τ j = 0) : ∃ P : CountedTileSet, P.Fits (numLegs h w) r n ∧ ∀ x, P.value h w x =
      ∑ y : Setting h w, ∏ i, ∑ τ,
        N τ ((List.range (numLegs h w)).map fun k => (nodeBits x y i k).toNat) * weight (cnt τ) := by
  have len (s) : ((single (numLegs h w)).ports s).length = numLegs h w := (List.length_map _).trans List.length_range
  obtain ⟨P, c, hg, ht, hc, hd, -, hv⟩ := hD (single (numLegs h w)) _ 1 2 m k Tag (fun _ => ()) cnt (fun _ => k) N hb le_rfl
    hm (single_good hb) (single_tight hb) fun τ => ⟨le_rfl, (len _).symm ▸ hN τ⟩
  refine ⟨⟨P, c, 0⟩, ⟨fun x R hR => ⟨(hg x R hR).1.trans (by simpa), (hg x R hR).2⟩, ht, fun t => (hd t).1, hc.trans hn,
    fun t j => ?_, by simp, fun t j hj => ?_, by simp⟩, fun x => ?_⟩
  · rcases (hd t).2 with e | ⟨τ, e⟩
    · simp [e]
    · simpa only [e, abs_of_nonneg (h0 τ j)] using h1 τ j
  · rcases (hd t).2 with e | ⟨τ, e⟩ <;> simp [e, h2 _ j hj]
  rw [Round.value_eq (P := ⟨P, c, 0⟩) hg, Round.frameSum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hv (x) : P.total (legWords (numLegs h w) x) (fun t => mono (c t)) =
      ∑ τ, N τ ((List.range (numLegs h w)).map fun k => (x k).toNat) • mono (cnt τ) :=
    (hv x).trans ((single_contraction hb _ x).trans (Finset.sum_congr rfl fun _ _ => ite_eq_left rfl))
  simp only [hv, Fintype.prod_sum, map_sum, Finset.prod_smul, Round.prod_mono, map_nsmul,
    Round.eval_mono, smul_zero, zero_add, weight_sum _ fun _ => h0 _]
  simp [Finset.prod_mul_distrib]

end GaussianFoundations.Seed.Circ
end

-- PlanarCrossing/Circuit/Main.lean
section
open Classical Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Circ

lemma fast_plane {h n K L b : ℕ} {ok : ℕ → ℕ → ℕ → Prop} (H : Fast h n K fun X a f => if ok X a f then 1 else 0)
    (hh : h ≤ L) (h2 : 2 ≤ L) (hb : 1 ≤ b) (hL : b ≤ L) (hX : ∀ X a f, ok X a f → X < 2 ^ b) :
    ∃ F, Plane (2 ^ (n + 3)) (4 * (4 * L + L ^ K + 2) ^ 2) b F ∧ ∀ x : ℕ → Bool,
      F ((List.range b).map fun k => (x k).toNat) =
        ∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), if ok (Nat.ofBits fun k : Fin b => x k) a f then 1 else 0 := by
  obtain ⟨l, hl, hl', hm⟩ := (H L hh h2).2 0
  have hp {a j k : ℕ} (ha : a < 2 ^ j) (hk : j ≤ k) : a < 2 ^ k := ha.trans_le (Nat.pow_le_pow_right two_pos hk)
  obtain ⟨F, hF, e⟩ := circuit_plane hl hm (fun (i : Fin 3 × Fin L) v => (v i.1 : ℕ).testBit i.2)
    (Function.bijective_iff_has_inverse.2 ⟨fun z i => ⟨Nat.ofBits fun k => z (i, k), Nat.ofBits_lt_two_pow _⟩,
      fun v => funext fun i => Fin.ext ((Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (v i).2)), fun z => by simp⟩)
    (by
      rintro _ ⟨i, k, rfl⟩
      exact (lt_or_ge k L).imp (fun hk => ⟨(i, ⟨k, hk⟩), rfl⟩) fun hk v => Nat.testBit_lt_two_pow (hp (v i).2 hk))
    hb fun k => (0, k.castLE hL)
  refine ⟨F, hF.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp; omega) _)), fun x => ?_⟩
  have key (v : Fin 3 → Fin (2 ^ L)) : ((if ok (v 0) (v 1) (v 2) then 1 else 0 : ℕ).testBit 0 = true ∧
      ∀ k : Fin b, (v 0 : ℕ).testBit k = x k) ↔ ok (v 0) (v 1) (v 2) ∧ (v 0 : ℕ) = Nat.ofBits fun k : Fin b => x k := by
    split <;> rename_i hv <;> simp only [hv, true_and, false_and, Nat.zero_testBit, Nat.testBit_one_zero, reduceCtorEq]
    exact ⟨fun e => by simp only [← e, Nat.ofBits_testBit, Nat.mod_eq_of_lt (hX _ _ _ hv)], fun e => by simp [e]⟩
  rw [e, ← sum_product', ← card_filter]
  simp only [Fin.val_castLE, key]
  have hlt := hp (Nat.ofBits_lt_two_pow fun k : Fin b => x k) hL
  generalize (Nat.ofBits fun k : Fin b => x k) = X at hlt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_bij (fun v _ => ((v 2).1, (v 1).1)) ?_ ?_ ?_ <;>
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_range, Fin.is_lt]
  · exact fun v hv => hv.2 ▸ hv.1
  · intro v hv v' hv' e
    ext i; fin_cases i
    exacts [hv.2.trans hv'.2.symm, congrArg Prod.snd e, congrArg Prod.fst e]
  · exact fun p hp => ⟨![⟨X, hlt⟩, ⟨p.2, hp.1.2⟩, ⟨p.1, hp.1.1⟩], ⟨hp.2, rfl⟩, rfl⟩

def Accepts (M : Machine) (h w w' : ℕ) (half : Bool) (e s X a f : ℕ) : Prop :=
  X < 2 ^ numLegs h w' ∧ expo M h X a f = e ∧ parity M a f = s ∧ f ∈ range 2 ∧ a ∈ range (2 ^ M.len) ∧
    Says h w w' X a f ∧ NodeAcceptsInput M h w w' half X a f

private structure Node (K : ℕ) where
  (h n w w' e s : ℕ)
  M : Machine
  half : Bool
  hn : 2 ≤ n
  hM : M.Fits h n K
  le : w ≤ h ^ K ∧ w' ≤ h ^ K ∧ e ≤ h ^ K ∧ s ≤ h ^ K

private lemma fast_accepts (K : ℕ) : ∀ᶠ K' in atTop, ∀ p : Node K,
    Fast p.h p.n K' fun X a f => if Accepts p.M p.h p.w p.w' p.half p.e p.s X a f then 1 else 0 :=
  eventually_fast Node.h Node.n Node.hn _ fun Ω _ P X a f hP hX ha hf => by
    have := hP.short Node.w K (·.le.1)
    have := hP.short Node.w' K (·.le.2.1)
    have := hP.short Node.e K (·.le.2.2.1)
    have := hP.short Node.s K (·.le.2.2.2)
    have := hP.short (·.M.len) K (·.hM.guess.len_le)
    have := hP.call₁ (·.M.sign) (·.hM.guess.sign) ha
    have := hP.call₁ (·.M.share) (·.hM.guess.share) ha
    have ok {u z : Ω → ℕ} (hu : Easy u) (hz : Easy z) : Test fun ω => (P ω).M.ok (u ω) (a ω) (z ω) = true :=
      .of_toNat (hP.call _ (·.hM.ok) hu ha hz)
    refine .ite ?_ (.const 1) (.const 0)
    simp only [Accepts, numLegs, expo, parity, Says, NodeAcceptsInput, mem_range]
    (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply ok | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply ok | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

def tagCounter (e s : ℕ) : Counter := fun j => if j = 0 then e else if j = 1 then s else 0

lemma tagCounter_nonneg (e s : ℕ) : 0 ≤ tagCounter e s := fun j => by simp only [tagCounter, Pi.zero_apply]; omega

lemma sum_accepts {M : Machine} {h w w' T L X : ℕ} {half} (hT : 1 ≤ T) (hs : ∀ a, M.share a ≤ T) (h1 : 1 ≤ L)
    (hL : M.len ≤ L) (hX : X < 2 ^ numLegs h w') : ∑ τ : Fin (T + 1) × Fin 2,
      (∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), if Accepts M h w w' half τ.1 τ.2 X a f then 1 else 0 : ℕ) *
        weight (tagCounter τ.1 τ.2) = ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half X a f := by
  have ext {A : ℕ} (hA : A ≤ 2 ^ L) (g : ℕ → ℝ) : ∑ a : Fin A, g a = ∑ a ∈ range (2 ^ L), if a ∈ range A then g a else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 (range_mono hA), sum_range]
  rw [ext (A := 2) (Nat.pow_le_pow_right two_pos h1) fun f => ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half X a f]
  simp only [Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  split <;> rename_i hf
  swap; · simp [Accepts, -mem_range, hf]
  rw [ext (Nat.pow_le_pow_right two_pos hL) fun a => nodeWeight M h w w' half X a f, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single ((⟨expo M h X a f, by have := hs a; unfold expo; split_ifs <;> omega⟩,
    ⟨parity M a f, by unfold parity; split <;> omega⟩) : Fin (T + 1) × Fin 2)]
  · rw [weight, ite_eq_left (tagCounter_nonneg _ _), nodeWeight, ← ite_and]
    simp [Accepts, hX, -mem_range, hf, tagCounter]
  · intro τ hτ
    rw [ite_eq_right fun e => hτ (Prod.ext (Fin.ext e.2.1.symm) (Fin.ext e.2.2.1.symm))]; simp

theorem machineClaim (hD : DrawClaim) : MachineClaim := fun K => by
  obtain ⟨A, hA, hA1⟩ := ((fast_accepts K).and (eventually_ge_atTop 1)).exists
  refine ⟨8 * (K + 4) * A + 4 * K + 22, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht h n w w' M half eh hn _ hw hw' hM
  have h2 : 2 ≤ h := eh ▸ le_trans (by simp) (Nat.le_self_pow (by omega) 16)
  have htn : t < n := Nat.lt_two_pow_self.trans_le hn
  have hp {i j : ℕ} (e : i ≤ j) : h ^ i ≤ h ^ j := Nat.pow_le_pow_right (by omega) e
  have hT : 1 ≤ h ^ K := hp K.zero_le
  have hL : h ≤ h ^ (K + 4) := Nat.le_self_pow (by omega) _
  have hb : 1 ≤ numLegs h w' := (hp (Nat.zero_le 3)).trans (Nat.le_add_right _ _)
  have hbL : numLegs h w' ≤ h ^ (K + 4) := calc
    _ ≤ h ^ 3 + h * h * h ^ K := by unfold numLegs; gcongr
    _ ≤ h ^ (K + 3) + h ^ (K + 3) := add_le_add (hp (by omega)) (le_of_eq_of_le (by ring) (hp (K + 2).le_succ))
    _ ≤ _ := by rw [← mul_two, pow_succ h (K + 3)]; gcongr
  choose N hN e using fun τ : Fin (h ^ K + 1) × Fin 2 => fast_plane (ok := Accepts M h w w' half τ.1 τ.2)
    (hA ⟨h, n, w, w', τ.1, τ.2, M, half, by omega, hM, by omega⟩) hL (h2.trans hL) hb hbL fun _ _ _ e => e.1
  have eh : h = 2 ^ (4 * t) := by rw [eh, pow_mul]; rfl
  have hk : 4 * (4 * h ^ (K + 4) + (h ^ (K + 4)) ^ A + 2) ^ 2 ≤ 2 ^ (8 * (K + 4) * A * t + 8) := calc
    _ ≤ 4 * (8 * (h ^ (K + 4)) ^ A) ^ 2 := by have := Nat.le_self_pow (n := A) (by omega) (h ^ (K + 4)); gcongr; omega
    _ = _ := by rw [eh]; ring
  have hK : h ^ K = 2 ^ (4 * K * t) := by rw [eh]; ring
  generalize 8 * (K + 4) * A = C at hk ⊢
  obtain ⟨P, hP, hv⟩ := kit_of_planes (r := (C + 4 * K + 22) * t) (n := (C + 4 * K + 22) * n) hD
    (fun τ : Fin (h ^ K + 1) × Fin 2 => tagCounter τ.1 τ.2) hb (Nat.le_self_pow (by omega) 2) hN
    (hk.trans (Nat.pow_le_pow_right two_pos (by nlinarith [Nat.zero_le (K * t)])))
    (calc _ ≤ 4 * 2 ^ (4 * K * t) * 2 ^ (C * t + 8) * (2 ^ (n + 3)) ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by simp; omega) hk)
      _ = 2 ^ ((C + 4 * K) * t + 3 * n + 19) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (C + 4 * K) htn.le]))
    (fun _ => tagCounter_nonneg _ _) (fun τ j => by
      have : h ^ K ≤ 2 ^ ((C + 4 * K + 22) * t) := hK.trans_le (Nat.pow_le_pow_right two_pos (by gcongr; omega))
      refine le_trans (b := ((h ^ K : ℕ) : ℤ)) ?_ (by exact_mod_cast this)
      unfold tagCounter; split_ifs <;> omega)
    fun τ j hj => by
      have : 2 ≤ j := by nlinarith [Nat.zero_le ((C + 4 * K) * t)]
      unfold tagCounter; split_ifs <;> omega
  refine ⟨P, hP, fun x => ?_⟩
  rw [hv, ← sum_nodeWeight (by omega) hw]
  simp only [e]
  exact sum_congr rfl fun y _ => prod_congr rfl fun i _ => sum_accepts hT hM.guess.share_le (by omega)
    (hM.guess.len_le.trans (hp (by omega))) (Nat.ofBits_lt_two_pow _)

end GaussianFoundations.Seed.Circ
end
end

-- PlanarCrossing/SortingNetworks/RoutingMachine.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Sorting

def dig (s x e : ℕ) : ℕ := x / 2 ^ (s * e) % 2 ^ s

lemma testBit_digit (s x e k : ℕ) : (dig s x e).testBit k = (decide (k < s) && x.testBit (k + s * e)) := by
  simp [dig, Nat.testBit_div_two_pow]

lemma digit_mod_two_pow {s x e n : ℕ} (h : e < n) : dig s (x % 2 ^ (s * n)) e = dig s x e := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < s <;> simp [testBit_digit, hk]
  intro _; nlinarith

lemma mod_eq_of_digit_eq {s x y n : ℕ} (h : ∀ e < n, dig s x e = dig s y e) : x % 2 ^ (s * n) = y % 2 ^ (s * n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [mul_add_one, pow_add, Nat.mod_mul, Nat.mod_mul, ih fun e he => h e (by omega)]
    exact congrArg (_ + _ * ·) (h n (by omega))

lemma sum_lt {s n : ℕ} {f : ℕ → ℕ} (h : ∀ e, f e < 2 ^ s) : ∑ e ∈ range n, f e * 2 ^ (s * e) < 2 ^ (s * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add_one, pow_add]; nlinarith [Nat.mul_le_mul_right (2 ^ (s * n)) (h n)]

lemma digit_sum_mul_two_pow {s n e : ℕ} {f : ℕ → ℕ} (h : ∀ e, f e < 2 ^ s) (he : e < n) :
    dig s (∑ e ∈ range n, f e * 2 ^ (s * e)) e = f e := by
  induction n, he using Nat.le_induction with
  | base =>
    rw [sum_range_succ, dig, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (sum_lt h), zero_add,
      Nat.mod_eq_of_lt (h e)]
  | succ n hn ih => rw [← digit_mod_two_pow hn, sum_range_succ, Nat.add_mul_mod_self_right, digit_mod_two_pow hn, ih]

def axis (H m : ℕ) : ℕ := ((sorter H).getD (m / 2) (0, 0)).1

def sense (H m : ℕ) : ℕ := ((sorter H).getD (m / 2) (0, 0)).2

lemma axis_sense {H : ℕ} (hH : 0 < H) (m : ℕ) : axis H m < H ∧ sense H m ≤ H := by
  unfold axis sense
  obtain h | h := lt_or_ge (m / 2) (sorter H).length
  · rw [List.getD_eq_getElem _ _ h]; exact mem_sorter (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; exact ⟨hH, hH.le⟩

def rows (H : ℕ) (f g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | 1 => g
  | m + 2 => layer (axis H m) (sense H m) (rows H f g m)

lemma rows_lt {H b : ℕ} {f g : ℕ → ℕ} (hf : ∀ p, f p < b) (hg : ∀ p, g p < b) : ∀ m p, rows H f g m p < b
  | 0, p => hf p
  | 1, p => hg p
  | m + 2, _ => layer_lt (rows_lt hf hg m)

lemma rows_eq {H D : ℕ} (f g : ℕ → ℕ) (hD : D ≤ (sorter H).length) :
    rows H f g (2 * D) = run ((sorter H).take D) f ∧ rows H f g (2 * D + 1) = run ((sorter H).take D) g := by
  induction D with
  | zero => exact ⟨rfl, rfl⟩
  | succ D ih =>
    obtain ⟨h0, h1⟩ := ih (by omega)
    have hD : D < _ := hD
    rw [List.take_succ_eq_append_getElem hD]
    change rows H f g (2 * D + 2) = _ ∧ rows H f g (2 * D + 1 + 2) = _
    simp only [rows, h0, h1, run, List.foldl_append]
    simp [axis, sense, show (2 * D + 1) / 2 = D by omega, hD]

structure Passes (H R : ℕ) (f g : ℕ → ℕ) (F : ℕ → ℕ → ℕ) : Prop where
  ends : ∀ p < 2 ^ H, F 0 p = f p ∧ F 1 p = g p ∧ F (2 * (sorter H).length) p = F (2 * (sorter H).length + 1) p
  step : ∀ m < R - 2, Step H (axis H m) (sense H m) (F m) (F (m + 2))

lemma passes_iff {H R : ℕ} {f g : ℕ → ℕ} {F : ℕ → ℕ → ℕ} (hH : 0 < H) (hR : 2 * H ^ 2 + 2 ≤ R) :
    Passes H R f g F ↔ bag (2 ^ H) f = bag (2 ^ H) g ∧ ∀ m < R, ∀ p < 2 ^ H, F m p = rows H f g m p := by
  have hl := length_sorter (H := H)
  have e := rows_eq f g (le_refl (sorter H).length)
  rw [List.take_length] at e
  rw [bag_eq_iff, ← e.1, ← e.2]
  constructor
  · intro h
    have key (m) : m < R → ∀ p < 2 ^ H, F m p = rows H f g m p := by
      induction m using Nat.twoStepInduction with
      | zero => exact fun _ p hp => (h.ends p hp).1
      | one => exact fun _ p hp => (h.ends p hp).2.1
      | more m ih _ => exact fun hm => (step_iff (axis_sense hH m).1 (ih (by omega))).1 (h.step m (by omega))
    exact ⟨fun p hp => by rw [← key _ (by omega) p hp, ← key _ (by omega) p hp, (h.ends p hp).2.2], key⟩
  · rintro ⟨h, key⟩
    refine ⟨fun p hp => ⟨key 0 (by omega) p hp, key 1 (by omega) p hp, ?_⟩, fun m hm => ?_⟩
    · rw [key _ (by omega) p hp, key _ (by omega) p hp, h p hp]
    · exact (step_iff (axis_sense hH m).1 (key m (by omega))).2 (key (m + 2) (by omega))

variable (M : Post) (h β s R : ℕ)

def Check (u a z q : ℕ) : Prop :=
  (dig s a q = M.send u (a / 2 ^ (s * (2 ^ β * R))) q ∧ dig s a (q + 2 ^ β) = M.recv u (a / 2 ^ (s * (2 ^ β * R))) q ∧
    dig s a (q + 2 ^ β * (2 * (sorter (h + β)).length)) = dig s a (q + 2 ^ β * (2 * (sorter (h + β)).length + 1))) ∧
  ∀ m < R - 2,
    let p := u % 2 ^ h + 2 ^ h * q
    let j := axis (h + β) m
    let d := p.testBit (sense (h + β) m)
    let a' := if j < h then dig (s * (2 ^ β * R)) z j else a
    let q' := (p + 2 ^ j) / 2 ^ h
    p.testBit j = false →
      dig s a (q + 2 ^ β * (m + 2)) = pick d (dig s a (q + 2 ^ β * m)) (dig s a' (q' + 2 ^ β * m)) ∧
      dig s a' (q' + 2 ^ β * (m + 2)) = pick (!d) (dig s a (q + 2 ^ β * m)) (dig s a' (q' + 2 ^ β * m))

def deliver : Machine where
  len := s * (2 ^ β * R) + M.len
  sign a := M.sign (a / 2 ^ (s * (2 ^ β * R)))
  share a := M.share (a / 2 ^ (s * (2 ^ β * R)))
  ok u a z := decide (M.ok u (a / 2 ^ (s * (2 ^ β * R))) ∧ ∀ q < 2 ^ β, Check M h β s R u a z q)

def home (p : ℕ) : Fin (2 ^ h) := ⟨p % 2 ^ h, Nat.mod_lt _ (by positivity)⟩

def spread (φ : Fin (2 ^ h) → ℕ → ℕ) (p : ℕ) : ℕ := φ (home h p) (p / 2 ^ h)

variable {M h β s R}

lemma spread_place (φ : Fin (2 ^ h) → ℕ → ℕ) (i : Fin (2 ^ h)) (q : ℕ) : spread h φ (i + 2 ^ h * q) = φ i q := by
  unfold spread; congr 1
  · simp [home, Nat.mod_eq_of_lt i.2]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt i.2, zero_add]

lemma forall_lt_mul {J V : ℕ} {P : ℕ → Prop} : (∀ p < J * V, P p) ↔ ∀ i < J, ∀ q < V, P (i + J * q) := by
  refine ⟨fun H i hi q hq => H _ (by nlinarith), fun H p hp => ?_⟩
  rw [← Nat.mod_add_div p J]
  exact H _ (Nat.mod_lt _ (Nat.pos_of_lt_mul_right hp)) _ (Nat.div_lt_of_lt_mul hp)

lemma forall_place {P : ℕ → Prop} : (∀ p < 2 ^ (h + β), P p) ↔ ∀ i : Fin (2 ^ h), ∀ q < 2 ^ β, P (i + 2 ^ h * q) := by
  rw [pow_add, forall_lt_mul, Fin.forall_iff]

lemma bag_spread (φ : Fin (2 ^ h) → ℕ → ℕ) :
    bag (2 ^ (h + β)) (spread h φ) = ∑ i, ∑ q ∈ range (2 ^ β), ({φ i q} : Multiset ℕ) := by
  rw [sum_comm, bag, pow_add]
  induction 2 ^ β with
  | zero => rfl
  | succ V ih =>
    rw [mul_add_one, sum_range_add, ih, sum_range_succ, sum_range (n := 2 ^ h)]
    simp only [add_comm (2 ^ h * V), spread_place]

lemma view_eq (a : Fin (2 ^ h) → ℕ) (i : Fin (2 ^ h)) {j q m : ℕ} (hm : m < R)
    (hp : i + 2 ^ h * q + 2 ^ j < 2 ^ (h + β)) :
    dig s (if j < h then dig (s * (2 ^ β * R))
      (∑ r ∈ range h, a (neighbour i r) % 2 ^ (s * (2 ^ β * R)) * 2 ^ (s * (2 ^ β * R) * r)) j else a i)
      ((i + 2 ^ h * q + 2 ^ j) / 2 ^ h + 2 ^ β * m) =
    spread h (fun i q => dig s (a i) (q + 2 ^ β * m)) (i + 2 ^ h * q + 2 ^ j) := by
  have e : home h (i + 2 ^ h * q + 2 ^ j) = neighbour i j := by simp [home, neighbour, add_right_comm _ (2 ^ h * q)]
  rw [pow_add] at hp
  have := Nat.div_lt_of_lt_mul hp
  rw [spread, e]
  split_ifs with hj
  · rw [digit_sum_mul_two_pow (fun _ => Nat.mod_lt _ (by positivity)) hj, digit_mod_two_pow]
    linarith [Nat.mul_le_mul_left (2 ^ β) (show m + 1 ≤ R from hm)]
  · obtain ⟨c, hc⟩ := pow_dvd_pow 2 (not_lt.1 hj)
    simp [neighbour, hc, Nat.mod_eq_of_lt i.2]

lemma input_mod (x : ℕ → ℕ) (i : Fin (2 ^ h)) : input h x i % 2 ^ h = i := by
  rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow (by norm_num) h))]
  simp [Nat.mod_eq_of_lt i.2]

lemma valid_iff_sorting (hh : 0 < h) (x : ℕ → ℕ) (a : Fin (2 ^ h) → ℕ) :
    (∀ i : Fin (2 ^ h), (deliver M h β s R).ok (input h x i) (a i)
      (∑ r ∈ range h, a (neighbour i r) % 2 ^ (s * (2 ^ β * R)) * 2 ^ (s * (2 ^ β * R) * r))) ↔
    (∀ i : Fin (2 ^ h), M.ok (input h x i) (a i / 2 ^ (s * (2 ^ β * R)))) ∧
    Passes (h + β) R (spread h fun i => M.send (input h x i) (a i / 2 ^ (s * (2 ^ β * R))))
      (spread h fun i => M.recv (input h x i) (a i / 2 ^ (s * (2 ^ β * R))))
      fun m => spread h fun i q => dig s (a i) (q + 2 ^ β * m) := by
  have up (m) (i : Fin (2 ^ h)) {q} (hq : q < 2 ^ β) :=
    up_lt (axis_sense (H := h + β) (by omega) m).1 (forall_place.1 (fun _ => id) i q hq)
  simp only [deliver, decide_eq_true_eq, Check, input_mod]
  refine forall_and.trans (and_congr_right' ⟨?_, ?_⟩)
  · refine fun H => ⟨forall_place.2 fun i q hq => ?_, fun m hm => forall_place.2 fun i q hq hb => ?_⟩
    · simpa only [spread_place, mul_zero, add_zero, mul_one] using (H i q hq).1
    · have := (H i q hq).2 m hm hb
      rw [view_eq a i (by omega) (up m i hq hb), view_eq a i (by omega) (up m i hq hb)] at this
      simpa only [spread_place] using this
  · refine fun H i q hq => ⟨?_, fun m hm hb => ?_⟩
    · simpa only [spread_place, mul_zero, add_zero, mul_one] using forall_place.1 H.ends i q hq
    · rw [view_eq a i (by omega) (up m i hq hb), view_eq a i (by omega) (up m i hq hb)]
      simpa only [spread_place] using forall_place.1 (H.step m hm) i q hq hb

theorem value_deliver (hh : 0 < h) (hR : 2 * (h + β) ^ 2 + 2 ≤ R) (hs : ∀ u a j, M.send u a j < 2 ^ s)
    (hr : ∀ u a j, M.recv u a j < 2 ^ s) (x : ℕ → ℕ) :
    (deliver M h β s R).value h (s * (2 ^ β * R)) x = M.value h (2 ^ β) x := by
  have key (a) := (valid_iff_sorting (M := M) (s := s) hh x a).trans (and_congr_right' (passes_iff (by omega) hR))
  simp only [bag_spread, forall_place, spread_place] at key
  rw [Machine.value, Post.value, ← sum_filter, ← sum_filter]
  have hl : 2 ^ (deliver M h β s R).len = 2 ^ (s * (2 ^ β * R)) * 2 ^ M.len := pow_add ..
  refine sum_bij (fun a _ i => ⟨a i / 2 ^ (s * (2 ^ β * R)), Nat.div_lt_of_lt_mul (hl ▸ (a i).2)⟩) ?_ ?_ ?_ fun _ _ => rfl
  · exact fun a ha => mem_filter.2 ⟨mem_univ _, (key _).1 (mem_filter.1 ha).2 |>.imp_right And.left⟩
  · intro a ha b hb e
    replace e (i) : (a i : ℕ) / 2 ^ (s * (2 ^ β * R)) = b i / 2 ^ (s * (2 ^ β * R)) := congrArg Fin.val (congrFun e i)
    have ha := ((key _).1 (mem_filter.1 ha).2).2.2
    have hb := ((key _).1 (mem_filter.1 hb).2).2.2
    simp only [e] at ha
    refine funext fun i => Fin.ext (Nat.ext_div_mod (e i) (mod_eq_of_digit_eq (forall_lt_mul.2 fun q hq m hm => ?_)))
    rw [ha m hm i q hq, hb m hm i q hq]
  · intro a ha
    let F := rows (h + β) (spread h fun i => M.send (input h x i) (a i)) (spread h fun i => M.recv (input h x i) (a i))
    have hF (i : Fin (2 ^ h)) (e) : F (e / 2 ^ β) (i + 2 ^ h * (e % 2 ^ β)) < 2 ^ s :=
      rows_lt (fun _ => hs ..) (fun _ => hr ..) ..
    have (i : Fin (2 ^ h)) : ∃ b : Fin (2 ^ (deliver M h β s R).len), (b : ℕ) / 2 ^ (s * (2 ^ β * R)) = a i ∧
        ∀ q < 2 ^ β, ∀ m < R, dig s b (q + 2 ^ β * m) = F m (i + 2 ^ h * q) := by
      have lt := sum_lt (n := 2 ^ β * R) (hF i)
      have eq := forall_lt_mul.1 fun e => digit_sum_mul_two_pow (n := 2 ^ β * R) (e := e) (hF i)
      generalize ∑ e ∈ range (2 ^ β * R), F (e / 2 ^ β) (i + 2 ^ h * (e % 2 ^ β)) * 2 ^ (s * e) = c at lt eq
      refine ⟨⟨c + 2 ^ (s * (2 ^ β * R)) * a i, hl ▸ forall_lt_mul.1 (fun _ => id) c lt _ (a i).2⟩, ?_, fun q hq m hm => ?_⟩
      · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, zero_add]
      · rw [← digit_mod_two_pow (forall_lt_mul.1 (fun _ => id) q hq m hm), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt,
          eq q hq m hm, Nat.add_mul_div_left _ _ (by positivity)]
        simp [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
    choose b e hb using this
    refine ⟨b, mem_filter.2 ⟨mem_univ _, (key _).2 ?_⟩, funext fun i => Fin.ext (e i)⟩
    simp only [e]
    exact (mem_filter.1 ha).2.imp_right (⟨·, fun m hm i q hq => hb i q hq m hm⟩)

end GaussianFoundations.Seed.Sorting
end
end

-- PlanarCrossing/SortingNetworks/Main.lean
section
namespace GaussianFoundations.Seed.Sorting

open Circ Filter

structure Par (K : ℕ) where
  (h n β : ℕ)
  M : Post
  hn : 2 ≤ n
  hβ : 2 ^ β ≤ h ^ K
  fits : M.Fits h n K

noncomputable def Par.machine {K : ℕ} (p : Par K) : Machine := deliver p.M p.h p.β (p.h ^ 6) (p.h ^ 4)

variable {Ω : Type} [Ctx Ω] {a b c : Ω → ℕ} {K : ℕ} {P : Ω → Par K}

lemma easy_digit (ha : Easy a) (hb : Easy b) (hc : Easy c) : Easy fun ω => dig (a ω) (b ω) (c ω) := by unfold dig; exact (hb.div_two_pow (ha.mul hc)).mod_two_pow ha

lemma easy_pick {d : Ω → Bool} (hd : Test fun ω => d ω = true) (ha : Easy a) (hb : Easy b) :
    Easy fun ω => pick (d ω) (a ω) (b ω) := by unfold pick; exact .ite hd (ha.max hb) (ha.min hb)

lemma axis_sense_le (H m : ℕ) : axis H m ≤ H ∧ sense H m ≤ H := by
  obtain rfl | hH := H.eq_zero_or_pos
  · simp [axis, sense, sorter]
  · exact (axis_sense hH m).imp_left le_of_lt

lemma short_axis (ha : Short a) (fa : Fixed a) (fb : Fixed b) : Short fun ω => axis (a ω) (b ω) :=
  .fixed ((fa.comp axis).app fb) (ha.tame.of_le fun _ => (axis_sense_le ..).1)

lemma short_sense (ha : Short a) (fa : Fixed a) (fb : Fixed b) : Short fun ω => sense (a ω) (b ω) :=
  .fixed ((fa.comp sense).app fb) (ha.tame.of_le fun _ => (axis_sense_le ..).2)

lemma short_depth (ha : Short a) (fa : Fixed a) : Short fun ω => (sorter (a ω)).length :=
  .fixed ((fa.comp sorter).comp _) ((ha.pow 2).tame.of_le fun _ => length_sorter)

lemma short_β (hP : IsPar Par.h Par.n P) : Short fun ω => (P ω).β :=
  hP.short Par.β K fun p => Nat.lt_two_pow_self.le.trans p.hβ

lemma easy_machine_ok (hP : IsPar Par.h Par.n P) (ha : Easy a) (hb : Easy b) (hc : Easy c) :
    Easy fun ω => ((P ω).machine.ok (a ω) (b ω) (c ω)).toNat := by
  have := hP.short (2 ^ ·.β) K Par.hβ
  have := short_β hP
  have hg : Easy fun ω => b ω / 2 ^ ((P ω).h ^ 6 * (2 ^ (P ω).β * (P ω).h ^ 4)) := by (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))
  have := Test.of_toNat (hP.call₂ _ (fun p => p.fits.ok) ha hg)
  have hP' := hP.weaken (Proj.id (Ω := Ω × ℕ)).fst
  have hq : Easy fun x : Ω × ℕ => x.2 := by (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))
  have := hP'.call _ (fun p => p.fits.send) ha.up hg.up hq
  have := hP'.call _ (fun p => p.fits.recv) ha.up hg.up hq
  clear hP' hq
  refine (Short.toNat (Test.congr ?_ fun _ => (@decide_eq_true_iff _ (_)).symm)).easy
  dsimp only [Check]
  (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_digit | apply easy_pick | apply short_axis | apply short_sense | apply short_depth | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_digit | apply easy_pick | apply short_axis | apply short_sense | apply short_depth | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))
  all_goals with_reducible (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done)

lemma Par.eventually_fits (K : ℕ) : ∀ᶠ K' in atTop, ∀ p : Par K, 2 ≤ p.h → p.machine.Fits p.h p.n K' := by
  have ok := eventually_fast Par.h Par.n Par.hn (fun (p : Par K) u a z => (p.machine.ok u a z).toNat)
    fun _ _ _ _ _ _ => easy_machine_ok
  have old (F : Par K → ℕ → ℕ) (hF : ∀ p, Fast p.h p.n K fun a _ _ => F p a) :=
    eventually_fast Par.h Par.n Par.hn (fun (p : Par K) a _ _ => F p (a / 2 ^ (p.h ^ 6 * (2 ^ p.β * p.h ^ 4))))
      fun _ _ _ _ _ _ hP ha _ _ => hP.call₁ F hF (by have := short_β hP; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done)))))
  filter_upwards [ok, old _ fun p => p.fits.guess.sign, old _ fun p => p.fits.guess.share,
    eventually_ge_atTop (6 + (K + 4) + K + 1)] with K' h1 h2 h3 hK p hh
  have le {k} : k ≤ K' → p.h ^ k ≤ p.h ^ K' := Nat.pow_le_pow_right (by omega)
  refine ⟨⟨le_trans ?_ ((pow_add_pow_le hh _ _).trans (le hK)), fun _ => (p.fits.guess.share_le _).trans (le (by omega)),
    h2 p, h3 p⟩, h1 p⟩
  refine add_le_add ?_ p.fits.guess.len_le
  rw [pow_add _ 6, pow_add _ K]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p.hβ)

end GaussianFoundations.Seed.Sorting

namespace GaussianFoundations.Seed

open Sorting Filter

theorem sortClaim : SortClaim := by
  intro K
  obtain ⟨K', hK'⟩ := (Par.eventually_fits K).exists
  refine ⟨K', ?_⟩
  filter_upwards [eventually_gt_atTop K] with t ht h n B M hh hn _ hB hM
  have e : 2 ^ (4 * t * B) = h ^ B := by rw [hh, pow_mul, pow_mul]; rfl
  have h16 : 16 ≤ h := hh ▸ Nat.le_self_pow (by omega) 16
  have h2 : 2 * t ≤ 2 ^ t := Nat.mul_le_pow (by norm_num) t
  have hβ : 4 * t * B ≤ h := calc
    _ ≤ 2 * t * (2 * t) := by nlinarith
    _ ≤ 2 ^ t * 2 ^ t := by gcongr
    _ ≤ h := by rw [hh, ← mul_pow]; gcongr; norm_num
  have hR : 2 * (h + 4 * t * B) ^ 2 + 2 ≤ h ^ 4 := calc
    _ ≤ 2 * (h + h) ^ 2 + 2 := by gcongr
    _ ≤ 16 ^ 2 * h ^ 2 := by nlinarith
    _ ≤ h ^ 2 * h ^ 2 := by gcongr
    _ = _ := by ring
  refine ⟨_, hK' ⟨h, n, 4 * t * B, M, by omega, e ▸ Nat.pow_le_pow_right (by omega) hB, hM⟩ (by dsimp only; omega), fun x => ?_⟩
  have := value_deliver (by omega) hR hM.send_lt hM.recv_lt x
  rwa [e, show h ^ 6 * (h ^ B * h ^ 4) = h ^ (B + 10) by ring] at this

end GaussianFoundations.Seed
end

-- CurveSquare/Convexity/Convolution.lean
section
namespace GaussianFoundations.Rules.Convex
open Filter Topology MeasureTheory Function GaussianFoundations.Flow
open scoped Pointwise
variable {Z : Flow} {β φ ψ : Z → ℝ} {ε : ℝ}

theorem tendsto_shift (p : IsProfile ψ) (z : Z) : Tendsto (fun u => Z.dist₁ (Z.shift u ψ) (Z.shift z ψ)) (𝓝 z) (𝓝 0) := by
  have c := (continuous_const (y := p.2.toL1 ψ)).compMeasurePreservingLp (ContinuousMap.curry ⟨fun x : Z × Z => x.2 * x.1⁻¹, by fun_prop⟩).continuous
    (fun u => measurePreserving_mul_right volume u⁻¹) ENNReal.one_ne_top
  replace c : Continuous fun u => (p.shift u).2.toL1 _ := c
  refine (tendsto_iff_norm_sub_tendsto_zero.1 (c.tendsto z)).congr fun u => ?_
  rw [← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl

theorem conv_apply (z : Z) : conv φ ψ z = ∫ y, φ y⁻¹ * ψ (y * z) := by rw [conv, ← integral_mul_right_eq_self _ z]; simp

theorem adj_conv : Z.adj (conv φ ψ) = conv (Z.adj ψ) (Z.adj φ) := by
  ext z
  rw [adj, conv_apply, conv, ← integral_const_mul]
  congr; ext y; have := Z.exp_pos y; simp [adj]; field_simp

theorem conv_smul (t : ℝ) : conv φ (t • ψ) = t • conv φ ψ := by ext; simp [conv, mul_left_comm _ t, integral_const_mul]

theorem support_conv : support (conv φ ψ) ⊆ tsupport φ * support ψ := fun z h =>
  let ⟨y, k⟩ := exists_ne_zero_of_integral_ne_zero h
  ⟨_, subset_tsupport _ (left_ne_zero_of_mul k), y, right_ne_zero_of_mul k, inv_mul_cancel_right z y⟩

theorem integrable_mul (o : IsOpenProfile φ) (p : IsProfile ψ) {f : Z → Z} (m : Measurable f := by fun_prop) : Integrable fun y => φ (f y) * ψ y :=
  o.bdd.elim fun _ h => p.2.bdd_mul (o.lsc.measurable.comp m).aestronglyMeasurable (.of_forall fun _ => (abs_of_nonneg (o.1 _)).trans_le (h ⟨_, rfl⟩))

theorem conv_add (o : IsOpenProfile φ) (p : IsProfile ψ) (q : IsProfile β) : conv φ (ψ + β) = conv φ ψ + conv φ β := by
  ext z; simp only [conv, Pi.add_apply, mul_add]; exact integral_add (integrable_mul o p) (integrable_mul o q)

theorem isOpen_conv (o : IsOpenProfile φ) (p : IsProfile ψ) : IsOpenProfile (conv φ ψ) := by
  suffices c : Continuous (conv φ ψ) from .of_continuous (.of_continuous c (.of_support_subset_isCompact (IsCompact.mul o.4 p.3)
    (support_conv.trans (Set.mul_subset_mul_left (subset_tsupport ψ)))) fun _ => integral_nonneg fun _ => mul_nonneg (o.1 _) (p.1 _)) c
  obtain ⟨c, hc⟩ := o.bdd
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (by simp) (fun u => ?_)
    (mul_zero c ▸ ((tendsto_shift p z⁻¹).comp (tendsto_inv z)).const_mul c))
  have i (z : Z) : Integrable fun y => φ y⁻¹ * ψ (y * z) := by simpa [shift] using integrable_mul (f := (·⁻¹)) o (p.shift z⁻¹)
  rw [conv_apply, conv_apply, ← integral_sub (i u) (i z), comp, dist₁, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (((p.shift _).2.sub (p.shift _).2).abs.const_mul c) (.of_forall fun y => ?_)
  simp only [shift, inv_inv, ← mul_sub, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_of_nonneg (o.1 _)).trans_le (hc ⟨_, rfl⟩)) (abs_nonneg _)

theorem conv_near (p : IsProfile ψ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z β, IsProfile β → (∀ σ, β σ ≠ 0 → dist σ z ≤ δ) → Z.dist₁ (conv ψ β) (mass β • Z.shift z ψ) ≤ ε * mass β := by
  obtain ⟨δ, hδ, k⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 ((tendsto_shift p 1).eventually_le_const hε)
  refine ⟨δ, hδ, fun z β q near => ?_⟩
  have i : Integrable (fun x : Z × Z => ψ (x.1 * x.2⁻¹) * β x.2) (volume.prod volume) := by
    simpa [comp_def, div_eq_mul_inv] using (measurePreserving_div_prod (volume : Measure Z) volume).integrable_comp_of_integrable (p.2.mul_prod q.2)
  have j := (i.sub ((p.shift z).2.mul_prod q.2)).abs
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) j.integral_prod_left (i.prod_right_ae.mono fun σ i => ?_)).trans ?_
  · exact le_trans (by simp [integral_sub i (q.2.const_mul _), integral_const_mul, conv, mass, mul_comm (∫ _, _)]) abs_integral_le_integral_abs
  rw [← integral_prod _ j, integral_prod_symm _ j, mass, ← integral_const_mul]
  refine integral_mono j.integral_prod_right (q.2.const_mul _) fun y => ?_
  by_cases e : β y = 0
  · simp [e]
  have := k (x := y * z⁻¹) (by simpa [← dist_mul_right (y * z⁻¹) 1 z] using near y e)
  rw [← dist₁_shift z, shift_shift, shift_one, inv_mul_cancel_right] at this
  simp only [Pi.sub_apply, ← sub_mul, abs_mul, abs_of_nonneg (q.1 y), integral_mul_const]
  exact mul_le_mul_of_nonneg_right this (q.1 y)

end GaussianFoundations.Rules.Convex
end

-- CurveSquare/Composition/SumsAndQuotients.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {A A' B B' N X X' Y Y' : L.Sub Unit} {S S' : Set Site} {J J' : C.Div} {u : ℝ}

theorem inf_sup (i : Indep X A) (j : Indep Y A) : X ⊓ Y ⊔ A = (X ⊔ A) ⊓ (Y ⊔ A) := by simpa using inf_sup_pow i j

theorem corner_eq (l : X' ≤ X) (l' : Y' ≤ Y) : (X ⊔ Y') ⊓ (X' ⊔ Y) = X ⊓ Y ⊔ (X' ⊔ Y') := by
  rw [sup_comm X, sup_inf_assoc_of_le _ (l'.trans le_sup_right), inf_comm, sup_inf_assoc_of_le _ l, inf_comm]; ac_rfl

theorem corner_inf (l : X' ≤ X) (l' : Y' ≤ Y) (i : Indep (X'.prod X) (Y'.prod Y)) : X ⊓ Y ⊓ (X' ⊔ Y') = X' ⊓ Y ⊔ X ⊓ Y' := by
  rw [inf_right_comm, inf_comm X, sup_inf_assoc_of_le _ l, sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans l'), inf_comm, sup_comm]

theorem corner (h : IsSubbundlePair X' X) (h' : IsSubbundlePair Y' Y) (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y) :
    Adds X' X Y' Y (X' ⊔ Y') (X ⊓ Y ⊔ (X' ⊔ Y')) ∧ ht (X ⊓ Y) + ht (X' ⊔ Y') ≤ ht (X ⊓ Y ⊔ (X' ⊔ Y')) + ht (X ⊓ Y ⊓ (X' ⊔ Y')) := by
  have ⟨a', a, l⟩ := h; have ⟨b', b, l'⟩ := h'
  have p := adds_inf h h'
  rw [← corner_inf l l' (by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left]))))))))] at p
  have k : ht (X ⊓ Y) + ht (X' ⊔ Y') ≤ ht (X ⊓ Y ⊔ (X' ⊔ Y')) + ht (X ⊓ Y ⊓ (X' ⊔ Y')) := by
    have e₁ := (adds_sup_pow h b').ht_eq; have e₂ := (adds_pow_quot h b).ht_eq
    have e₃ := ht_sup_add_inf (X := X ⊓ Y ⊔ (X' ⊔ Y')) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) a
    rw [show X ⊓ Y ⊔ (X' ⊔ Y') ⊔ X = X ⊔ Y' by order, show (X ⊓ Y ⊔ (X' ⊔ Y')) ⊓ X = X' ⊔ X ⊓ Y by
      rw [← corner_eq l l', inf_comm X Y, ← sup_inf_assoc_of_le _ l]; order] at e₃
    simp at e₁ e₂; linarith [p.ht_eq]
  exact ⟨p.alike (alike_of_sup_inf p.isSubbundlePair_tensor ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), le_sup_right⟩ rfl rfl (by linarith)), k⟩

variable (C) in
def Core (S : Set Site) : Class L := C.Alg ⊓ (Bdl ⊓ On S)

namespace Core

theorem alg (h : Core C S A) : C.Alg A := h.1
theorem reg (h : Core C S A) : C.Reg A := C.alg_reg h.1
theorem bundle_of_core (h : Core C S A) : Bdl A := h.2.1
theorem on (h : Core C S A) : On S A := h.2.2
theorem mono (h : Core C S A) (l : S ⊆ S') : Core C S' A := ⟨h.1, h.2.1, On.mono h.2.2 l⟩
theorem inl (h : Core C S A) (S') : Core C (S ∪ S') A := mono h Set.subset_union_left
theorem inr (h : Core C S' A) (S) : Core C (S ∪ S') A := mono h Set.subset_union_right
theorem off {x : Factor C} (h : Core C S A) (d : Disjoint S x.sites) : x.Off A := ⟨reg h, On.compl (on h) d.symm⟩
theorem indep (h : Core C S A) (h' : Core C S' B) (d : Disjoint S S') : Indep A B := On.indep (on h) (on h') d
theorem of_const (c : C.Const A) (o : On S A) : Core C S A := ⟨C.const_alg c, C.subbundle_of_const c, o⟩

end Core

theorem indep_Γ (x : Factor C) (i : Indep X A) (o : On x.sitesᶜ X) : Indep X (x.Γ A) := by
  obtain ⟨S, a, k⟩ := i.symm
  exact (On.indep_compl (x.on_Γ Set.subset_union_left (On.inr a)) (Set.compl_union .. ▸ On.inter o k)).symm

theorem rk_Γ (x : Factor C) (o : x.Off A) : x.width * rk (x.Γ A) = x.width * rk A - ht A + h1 ⊥ A x.width := by
  have := h0_sub_h1 ⊥ A x.width; rw [x.rk_Γ A o]; simp at this; linarith

theorem h0_quot_le (x : Factor C) (o : x.Off A) (b : Bdl A) (c : C.Const N) (o' : On x.sitesᶜ N) (p : 0 ≤ u) (l : u ≤ x.width) :
    h0 (A ⊓ N) A u ≤ x.width * exc ((x.Γ A ⊔ N) ⊓ (x.T u ⊔ N)) N + h1 ⊥ (A ⊓ N) x.width := by
  have q : IsSubbundlePair (A ⊓ N) A := ⟨by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), b, inf_le_left⟩
  have e := h0_step q (-u); have b' := bundle_step q (-u); have l₁ := le_step q (-u); have l₂ := step_le q (-u)
  have f : x.Off (step (A ⊓ N) A (-u)) := ⟨C.reg_step (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) o.1 q _, on_step q (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) o.2 _⟩
  generalize step (A ⊓ N) A (-u) = X at *
  have r := rk_sup_add_inf X N; have h₁ := rk_sup_add_inf (x.Γ X) (x.Γ N)
  rw [← x.Γ_inf, x.Γ_eq N] at h₁
  rw [show X ⊓ N = A ⊓ N by order] at r h₁
  have n : N ≤ x.Γ (X ⊔ N) := (x.Γ_eq N).ge.trans (x.Γ_mono le_sup_right)
  have m := x.Γ_mono (le_sup_left : X ≤ X ⊔ N); have m' := x.Γ_mono l₂
  have h₂ : exc (x.Γ X ⊔ N) (x.T u ⊔ N) ≤ exc (x.Γ (X ⊔ N)) (x.Γ (X ⊔ N) ⊓ x.T u ⊔ N) := excess_mono₃ (sup_le m n) (by gcongr; simp)
  have h₃ := rk_sup_add_inf (x.Γ (X ⊔ N) ⊓ x.T u) N
  have h₄ : rk ((x.Γ X ⊔ N) ⊓ (x.T u ⊔ N)) ≤ rk ((x.Γ A ⊔ N) ⊓ (x.T u ⊔ N)) := by apply rk_mono; exact inf_le_inf (sup_le_sup (x.Γ_mono (by assumption)) le_rfl) le_rfl
  rw [excess_of_ge₂ (sup_le inf_le_left n), excess_eq_rank_sub_rank_inf₂] at h₂
  rw [inf_right_comm, inf_eq_right.2 n, Indep.rk_inf (R := N) x.indep'] at h₃
  have k : rk (x.Γ X) - rk (x.Γ (A ⊓ N)) - rk (x.Γ (X ⊔ N)) + rk (x.Γ (X ⊔ N) ⊓ x.T u) + rk N * (1 - rk (x.T u)) ≤ exc ((x.Γ A ⊔ N) ⊓ (x.T u ⊔ N)) N := by
    rw [excess_of_ge₂ (by simp)]; linarith
  have t := x.rk_T l; rw [max_eq_left p] at t; rw [neg_neg] at e
  linarith [mul_le_mul_of_nonneg_left k x.width_pos.le, rk_Γ x f, rk_Γ x (A := A ⊓ N) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), x.rk_Γ (X ⊔ N), x.rk_Γ_T (X ⊔ N) l,
    h0_le_add' (X ⊔ N) l, h1_nonneg (isSubbundlePair_bot b') x.width, congrArg (rk N * ·) t, congrArg ((x.width - u) * ·) r]

theorem le_of_len (x : Factor C) (d : Disjoint S x.sites) (b : Core C S B) (c : C.Const X) (o : On S X) (h : C.len J' B X ≤ 0) (J) :
    x.Γ B ⊓ x.van J ≤ X ⊔ x.van (J + J') :=
  excess_eq_zero₂.1 <| (exc_nonneg ..).antisymm' <| nonpos_of_mul_nonpos_right
    ((x.excess_le_length (Core.reg b) (Core.bundle_of_core b) (Core.off b d).2 c (On.compl o d.symm) J J').trans h) x.width_pos

variable [C.Wide]

variable (C) in
theorem exists_wider (s : S.Countable) : ∃ x : ℕ → Factor C, Tendsto (fun n => (x n).width) atTop atTop ∧ ∀ n, Disjoint S (x n).sites := by
  choose x l d using fun n : ℕ => C.exists_factor s n
  exact ⟨x, tendsto_atTop_mono l tendsto_natCast_atTop_atTop, d⟩

omit [C.Wide] in
theorem len_nonpos {x : ℕ → Factor C} (t : Tendsto (fun n => (x n).width) atTop atTop) (d : ∀ n, Disjoint S (x n).sites) (b : Core C S B)
    (c : C.Const X) (o : On S X) {e : ℝ → ℝ} (z : Tendsto e atTop (𝓝 0))
    (h : ∀ n, (x n).width * exc ((x n).Γ B) (X ⊔ (x n).van J) ≤ e (x n).width) : C.len J B X ≤ 0 := by
  have := (z.add ((tendsto_h1 (isSubbundlePair_bot (Core.bundle_of_core b))).comp (tendsto_atTop_add_const_right _ (-C.degree J) tendsto_id))).comp t
  rw [add_zero] at this
  exact ge_of_tendsto' this fun n =>
    ((x n).length_le_excess (Core.reg b) (Core.bundle_of_core b) (Core.off b (d n)).2 c (On.compl o (d n).symm) J).trans (add_le_add (h n) le_rfl)

theorem len_sup (s : S.Countable) (a : Core C S A) (a' : Core C S A') (c : C.Const X) (o : On S X) (p : ht A + ht A' ≤ ht (A ⊔ A') + ht (A ⊓ A'))
    (h : ∀ x : Factor C, Disjoint S x.sites → x.Γ A ⊔ x.Γ A' ≤ X ⊔ x.van J) : C.len J (A ⊔ A') X ≤ 0 := by
  obtain ⟨x, t, d⟩ := exists_wider C s
  have u := Class.sup _ a a'; have i := Class.inf _ a a'
  have z := (tendsto_h1 (isSubbundlePair_bot (Core.bundle_of_core u))).add (tendsto_h1 (isSubbundlePair_bot (Core.bundle_of_core i)))
  rw [add_zero] at z
  refine len_nonpos t d u c o z fun n => ?_
  specialize d n; generalize x n = x at d
  refine (mul_le_mul_of_nonneg_left (excess_mono₃ le_rfl (h x d)) x.width_pos.le).trans ?_
  rw [excess_of_ge₂ (sup_le (x.Γ_mono le_sup_left) (x.Γ_mono le_sup_right))]
  linarith [congrArg (x.width * ·) (x.Γ_inf A A' ▸ rk_sup_add_inf (x.Γ A) (x.Γ A')), congrArg (x.width * ·) (rk_sup_add_inf A A'),
    rk_Γ x (Core.off a d), rk_Γ x (Core.off a' d), rk_Γ x (Core.off u d), rk_Γ x (Core.off i d),
    h1_nonneg (isSubbundlePair_bot (Core.bundle_of_core a)) x.width, h1_nonneg (isSubbundlePair_bot (Core.bundle_of_core a')) x.width]

theorem len_corner (s : S.Countable) (s' : S'.Countable) (d : Disjoint S S') (a : Core C S A) (b : Core C S' B) (b' : Core C S' B')
    (c : C.Const X) (o : On S X) (c' : C.Const Y) (o' : On S' Y) (l : B' ≤ B) (l' : B' ≤ Y) (h : C.len J A X ≤ 0) (h' : C.len J' B Y ≤ 0) :
    C.len (J + J') ((A ⊔ B') ⊓ (X ⊔ B)) (X ⊔ Y) ≤ 0 := by
  have k := Core.of_const c o; have a' := Class.inf _ a k
  have u : On (S ∪ S') (X ⊔ Y) := Class.sup _ (On.inl o) (On.inr o')
  rw [show (A ⊔ B') ⊓ (X ⊔ B) = (A ⊔ B') ⊓ (A ⊓ X ⊔ B) by rw [inf_sup (Core.indep a b d) (Core.indep k b d)]; order, corner_eq inf_le_left l]
  refine len_sup (s.union s') (Class.inf _ (Core.inl a _) (Core.inr b _)) (Class.sup _ (Core.inl a' _) (Core.inr b' _)) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) u
    (corner ⟨Core.bundle_of_core a', Core.bundle_of_core a, inf_le_left⟩ ⟨Core.bundle_of_core b', Core.bundle_of_core b, l⟩ (Core.on a') (Core.on a)
      (On.compl (Core.on b') d) (On.compl (Core.on b) d)).2 fun x e => sup_le ?_ (le_sup_of_le_left ?_)
  · rw [Set.disjoint_union_left] at e
    calc x.Γ (A ⊓ B) ≤ (x.Γ B ⊔ X) ⊓ (x.van J ⊔ X) := by
          have := le_of_len x e.1 a c o h 0; simp only [Factor.van_zero, inf_top_eq, zero_add] at this; rw [x.Γ_inf]; order
      _ = x.Γ B ⊓ x.van J ⊔ X := (inf_sup (indep_Γ x (Core.indep k b d) (Core.off k e.1).2).symm (x.indep (x.on_van J) (Core.off k e.1).2)).symm
      _ ≤ _ := by have := le_of_len x e.2 b c' o' h' J; order
  · exact (x.Γ_mono (sup_le_sup inf_le_right l')).trans (x.Γ_const (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (On.compl u e.symm)).le

end GaussianFoundations.Rules.Compose
end
end

-- SlidingFunctions/IntegerTraces/Place.lean
section
namespace GaussianFoundations.SlidingFunctions.Traces
open GaussianFoundations.Motives Filter MeasureTheory Set
open Integers (placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {p : Nat.Primes}
  {H : Subgroup GalQ} {σ : GalQ}

def ConjMod (p : ℕ) (H : Subgroup GalQ) (σ τ : GalQ) : Prop := ∃ g ∈ H, (g * σ * g⁻¹)⁻¹ * τ ∈ inertia p

theorem measurableSet_conjMod (o : IsOpen (H : Set GalQ)) (σ) : MeasurableSet {z | ConjMod p H σ (T.galois z)} := by
  have c := ((H.isClosed_of_isOpen o).isCompact.prod (isClosed_inertia p).isCompact).image (f := fun x => x.1 * σ * x.1⁻¹ * x.2) (by fun_prop)
  convert (c.isClosed.preimage (map_continuous T.galois)).measurableSet using 1
  exact Set.ext fun z => ⟨fun ⟨g, m, i⟩ => ⟨(g, _), ⟨m, i⟩, mul_inv_cancel_left ..⟩,
    fun ⟨x, m, e⟩ => ⟨x.1, m.1, by rw [← e, inv_mul_cancel_left]; exact m.2⟩⟩

theorem conjMod_mul {z u : Z} (m : u ∈ T.inertia p) : ConjMod p H σ (T.galois (z * u)) ↔ ConjMod p H σ (T.galois z) := by
  simp only [ConjMod, map_mul, ← mul_assoc, mul_mem_cancel_right (T.galois_inertia p u m)]

theorem isFrobMod_cls (p : Nat.Primes) : IsFrobMod p (T.galois (T.cls p)) := by
  have a : ∀ᵐ v ∂placesOver D p, ConjMod p ⊤ (T.galois (T.cls p)) (T.galois (T.θ (p, v))) :=
    (T.law p (measurableSet_conjMod T (H := ⊤) isOpen_univ _).compl fun z h u m => mt (conjMod_mul T m).1 h).trans
      (measure_mono_null (fun g h => h.2 ⟨T.galois g, trivial, by simp [mul_assoc]⟩) measure_empty)
  obtain ⟨v, ⟨g, -, i⟩, f⟩ := (a.and (T.isFrobenius p)).exists
  simpa [mul_assoc] using (IsFrobMod.mul f (inv_mem i)).conj g⁻¹

theorem measure_conjMod_pos (o : IsOpen (H : Set GalQ)) (f : IsFrobMod p σ) : 0 < placesOver D p {v | ConjMod p H σ (T.galois (T.θ (p, v)))} := by
  refine lt_of_lt_of_eq ?_ (T.law p (measurableSet_conjMod T o σ) fun z h u m => (conjMod_mul T m).2 h).symm
  obtain ⟨g, i⟩ := f.exists_conj p.2 (isFrobMod_cls T p)
  obtain ⟨z, e⟩ := T.surjective g⁻¹
  let t := Z.real (Z.pos z - 1 / 2)
  have u : IsOpen {y | Z.pos y ∈ Ioo 0 1 ∧ T.galois (y * t) * g ∈ H} :=
    (isOpen_Ioo.preimage Z.continuous_pos).inter (o.preimage (f := fun y => T.galois (y * t) * g) (by fun_prop))
  refine (u.measure_pos volume ⟨z * t⁻¹, by norm_num [t, Z.pos_mul, Z.pos_real], by simp [e]⟩).trans_le
    (measure_mono fun y h => ⟨⟨h.1.1.le, by simpa using h.1.2⟩, _, h.2, ?_⟩)
  rw [show y * T.cls p * y⁻¹ = y * t * T.cls p * (y * t)⁻¹ by rw [mul_assoc y t, Z.real_comm]; simp [t, mul_assoc]]
  convert (inertia_normal p).conj_mem _ i (T.galois (y * t)) using 1
  simp [mul_assoc]

end GaussianFoundations.SlidingFunctions.Traces
end

