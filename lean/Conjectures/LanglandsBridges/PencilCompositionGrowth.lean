import Mathlib

namespace PcLow
open PowerSeries Finset
noncomputable section

def Good (p : PowerSeries ℝ) : Prop := coeff 0 p = 1 ∧ ∀ n, 0 ≤ coeff n p

theorem goodOne : Good 1 := by
  refine ⟨coeff_zero_one, fun n => ?_⟩
  rw [coeff_one]
  split <;> norm_num

variable {p q : PowerSeries ℝ}

theorem Good.mul (hp : Good p) (hq : Good q) : Good (p * q) := by
  constructor
  · simpa only [coeff_zero_eq_constantCoeff_apply, map_mul, (show constantCoeff p = 1 by
      simpa only [coeff_zero_eq_constantCoeff_apply] using hp.1), one_mul] using hq.1
  · intro n
    rw [coeff_mul]
    exact sum_nonneg (fun i _ => mul_nonneg (hp.2 _) (hq.2 _))

theorem Good.pow (hp : Good p) (k : ℕ) : Good (p ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact goodOne
  | succ k ih => rw [pow_succ]; exact ih.mul hp

theorem Good.cross (hp : Good p) (hq : Good q) (i j : ℕ) :
    coeff i p * coeff j q ≤ coeff (i+j) (p*q) := by
  rw [coeff_mul]
  exact single_le_sum (f := fun t : ℕ × ℕ => coeff t.1 p * coeff t.2 q)
    (fun t _ => mul_nonneg (hp.2 _) (hq.2 _))
    (show (i,j) ∈ antidiagonal (i+j) by simp)

theorem Good.keep (hp : Good p) (hq : Good q) (i : ℕ) :
    coeff i p ≤ coeff i (p*q) := by
  simpa only [hq.1, mul_one, Nat.add_zero] using hp.cross hq i 0

theorem Good.add (hp : Good p) (hq : Good q) {n : ℕ} (hn : 0 < n) :
    coeff n p + coeff n q ≤ coeff n (p*q) := by
  rw [coeff_mul]
  have h : ({(n,0),(0,n)} : Finset (ℕ × ℕ)) ⊆ antidiagonal n := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp
  have le := sum_le_sum_of_subset_of_nonneg (f := fun t : ℕ × ℕ => coeff t.1 p * coeff t.2 q)
    h (fun t _ _ => mul_nonneg (hp.2 _) (hq.2 _))
  simpa [hn.ne', hp.1, hq.1, show constantCoeff p = 1 by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hp.1, show constantCoeff q = 1 by
    simpa only [coeff_zero_eq_constantCoeff_apply] using hq.1] using le

theorem pow_ge (hp : Good p) {n : ℕ} (hn : 0 < n) (he : 1 ≤ coeff n p) (k : ℕ) :
    (k : ℝ) ≤ coeff n (p^k) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero]; exact goodOne.2 _
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    exact (add_le_add ih he).trans ((hp.pow k).add hp hn)

def atom (d : ℕ) : PowerSeries ℝ :=
  if d % 2 = 1 then (1 + X^d) else (1 - X^d)⁻¹

theorem atom_good (d : ℕ) (hd : 0 < d) : Good (atom d) ∧ 1 ≤ coeff d (atom d) := by
  unfold atom
  split
  · refine ⟨⟨?_,?_⟩,?_⟩
    · rw [map_add, coeff_zero_one, coeff_X_pow, if_neg hd.ne, add_zero]
    · intro n
      rw [map_add, coeff_one, coeff_X_pow]
      split_ifs <;> norm_num
    · rw [map_add, coeff_X_pow_self]
      exact le_add_of_nonneg_left (goodOne.2 _)
  · let p := ((1 - X^d : PowerSeries ℝ)⁻¹)
    have eq : p = 1 + X^d * p := by
      apply sub_eq_iff_eq_add.mp
      rw [← one_sub_mul]
      exact PowerSeries.mul_inv_cancel _ (by simp [hd.ne'])
    have ec (n : ℕ) : coeff n p = coeff n 1 + (if d ≤ n then coeff (n-d) p else 0) := by
      conv_lhs => rw [eq, map_add, coeff_X_pow_mul']
    have e0 : coeff 0 p = 1 := by rw [ec, if_neg (by omega), add_zero, coeff_zero_one]
    refine ⟨⟨e0, ?_⟩, ?_⟩
    · intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rw [ec]
        apply add_nonneg (goodOne.2 _)
        split
        · exact ih _ (by omega)
        · exact le_rfl
    · change 1 ≤ coeff d p
      rw [ec d, if_pos le_rfl, Nat.sub_self, e0]
      exact le_add_of_nonneg_left (goodOne.2 _)

def factor (L : ℕ → ℕ) (d : ℕ) : PowerSeries ℝ :=
  if 3 ∣ d then 1 else (atom d)^(L d)

theorem good_factor (L : ℕ → ℕ) (d : ℕ) (hd : 0 < d) : Good (factor L d) := by
  unfold factor
  split
  · exact goodOne
  · exact (atom_good d hd).1.pow _

theorem factor_ge (L : ℕ → ℕ) (d : ℕ) (hd : 0 < d) (hn : ¬ 3 ∣ d) :
    (L d : ℝ) ≤ coeff d (factor L d) := by
  rw [factor, if_neg hn]
  exact pow_ge (atom_good d hd).1 hd (atom_good d hd).2 _

theorem good_prod (L : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i) :
    Good (∏ d ∈ s, factor L d) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact goodOne
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (good_factor L i (hs i (mem_insert_self _ _))).mul
      (ih (fun j hj => hs j (mem_insert_of_mem hj)))

theorem retain (L : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i)
    {d : ℕ} (hd : d ∈ s) (hn : ¬ 3 ∣ d) :
    (L d : ℝ) ≤ coeff d (∏ i ∈ s, factor L i) := by
  rw [← mul_prod_erase s (factor L) hd]
  exact (factor_ge L d (hs _ hd) hn).trans ((good_factor L d (hs _ hd)).keep
    (good_prod L _ (fun j hj => hs j (mem_of_mem_erase hj))) d)

theorem lower (L : ℕ → ℕ) (hL : ∀ n, 0 < n → 0 < L n) :
    let X := (PowerSeries.X : PowerSeries ℝ)
    let h := fun n : ℕ =>
      PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n, if 3 ∣ d then 1 else
        if d % 2 = 1 then (1 + X ^ d) ^ (L d) else ((1 - X ^ d)⁻¹) ^ (L d))
    (∀ n, 0 ≤ h n) ∧ (∀ n, 2 ≤ n → 0 < h n) ∧
    (∀ j : ℕ, (L (3*j+2) : ℝ) ≤ h (3*j+2)) := by
  intro X h
  have he (n) : h n = coeff n (∏ d ∈ Icc 1 n, factor L d) := by
    unfold h
    congr 1
    apply prod_congr rfl
    intro d _
    unfold factor atom
    split_ifs <;> rfl
  have pos (n : ℕ) : ∀ i ∈ Icc 1 n, 0 < i := fun _ hi => (mem_Icc.mp hi).1
  refine ⟨fun n => by rw [he]; exact (good_prod L _ (pos n)).2 _, ?_, ?_⟩
  · intro n hn
    rw [he]
    by_cases hn3 : 3 ∣ n
    · let s := (Icc 1 n).erase (n-1)
      have hn3' : ¬ 3 ∣ n - 1 := by omega
      have hnm : n-1 ∈ Icc 1 n := mem_Icc.mpr (by omega)
      have hp : ∀ i ∈ s, 0 < i := fun i hi => pos n i (mem_of_mem_erase hi)
      have h1 : 1 ∈ s := mem_erase.mpr ⟨by omega, mem_Icc.mpr (by omega)⟩
      have hq : 0 < coeff 1 (∏ i ∈ s, factor L i) :=
        lt_of_lt_of_le (by exact_mod_cast hL 1 (by decide)) (retain L s hp h1 (by decide))
      have hpp : 0 < coeff (n-1) (factor L (n-1)) :=
        lt_of_lt_of_le (by exact_mod_cast hL (n-1) (by omega)) (factor_ge L _ (by omega) hn3')
      have hh := (mul_pos hpp hq).trans_le ((good_factor L (n-1) (by omega)).cross
        (good_prod L s hp) (n-1) 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
      rw [← mul_prod_erase (Icc 1 n) (factor L) hnm]
      exact hh
    · exact lt_of_lt_of_le (by exact_mod_cast hL n (by omega))
        (retain L _ (pos n) (mem_Icc.mpr (by omega)) hn3)
  · intro j
    rw [he]
    exact retain L _ (pos _) (mem_Icc.mpr (by omega)) (by omega)

end
end PcLow



namespace PcWords
open Finset
open scoped Classical
noncomputable section

def ok (n : ℕ) := 2 ≤ n ∧ n % 3 ≠ 1

def words (n : ℕ) : Finset (List ℕ) :=
  (univ.image (fun c : Composition n => c.blocks)).filter (fun x => ∀ i ∈ x, ok i)

theorem mem {n : ℕ} {x : List ℕ} :
    x ∈ words n ↔ x.sum = n ∧ ∀ i ∈ x, ok i := by
  rw [words, mem_filter]
  constructor
  · rintro ⟨hx,ho⟩
    obtain ⟨c,_,rfl⟩ := mem_image.mp hx
    exact ⟨c.blocks_sum, ho⟩
  · rintro ⟨hx,ho⟩
    exact ⟨mem_image.mpr ⟨⟨x, fun {i} hi => (show 0 < 2 by decide).trans_le (ho i hi).1, hx⟩,
      mem_univ _, rfl⟩, ho⟩

def total (u : ℕ → ℝ) (n : ℕ) := ∑ x ∈ words n, (x.map u).prod

theorem posTotal (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (n : ℕ) : 0 ≤ total u n := by
  apply sum_nonneg
  intro x _
  apply List.prod_nonneg
  intro y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact hu i

theorem zeroTotal (u : ℕ → ℝ) : total u 0 = 1 := by
  have he : words 0 = {[]} := by
    ext x
    rw [mem_singleton]
    constructor
    · intro hx
      obtain ⟨h,_⟩ := mem_filter.mp hx
      obtain ⟨c,_,rfl⟩ := mem_image.mp h
      exact c.blocks_eq_nil.mpr rfl
    · rintro rfl
      exact mem.mpr ⟨rfl, by simp⟩
  rw [total,he,sum_singleton]
  rfl

theorem nextTotal (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hz : ∀ n, ¬ ok n → u n = 0)
    (n : ℕ) (_hn : 0 < n) :
    (∑ i ∈ Icc 1 n, u i * total u (n-i)) ≤ total u n := by
  let s := (Icc 1 n).filter ok
  let f (i : ℕ) := (words (n-i)).image (List.cons i)
  have hd : Set.PairwiseDisjoint (↑s) f := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,he⟩ := mem_image.mp hy
    exact hij (List.cons.inj he).1.symm
  have hsub : s.biUnion f ⊆ words n := by
    intro y hy
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hy
    obtain ⟨x,hxm,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,hm⟩ := mem.mp hxm
    obtain ⟨hi',ho⟩ := mem_filter.mp hi
    refine mem.mpr ⟨by rw [List.sum_cons, hs, Nat.add_sub_of_le (mem_Icc.mp hi').2], ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ho
    · exact hm _ hj
  calc
    _ = ∑ i ∈ s, u i * total u (n-i) := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro i hi hn'
      have hi' : ¬ ok i := fun h => hn' (mem_filter.mpr ⟨hi,h⟩)
      rw [hz _ hi', zero_mul]
    _ = ∑ x ∈ s.biUnion f, (x.map u).prod := by
      rw [sum_biUnion hd]
      refine sum_congr rfl fun i _ => ?_
      unfold f total
      rw [sum_image (fun _ _ _ _ h => (List.cons.inj h).2), mul_sum]
      exact sum_congr rfl fun _ _ => by rw [List.map_cons, List.prod_cons]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro x _ _
      apply List.prod_nonneg
      intro y hy
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      exact hu i

def wt (n : ℕ) : ℝ := if ok n then ((n - 1 : ℕ) : ℝ) else 0

theorem wtProd (x : List ℕ) (hx : ∀ i ∈ x, ok i) :
    (x.map wt).prod = ((x.map (fun i => i-1)).prod : ℕ) := by
  induction x with
  | nil => simp
  | cons i x ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,Nat.cast_mul,
      ih (fun j hj => hx _ (List.mem_cons_of_mem _ hj))]
    rw [wt, if_pos (hx i List.mem_cons_self)]

theorem bounds (g n b t : ℕ) (B : Fin t → ℕ) (S : List ℕ → Finset (Fin t))
    (h : ℕ → ℝ) (hh : ∀ i, 2 ≤ i → 0 < h i) (hb : 0 < b)
    (hs : ∀ x y, x ≠ y → Disjoint (S x) (S y))
    (hB : ∀ x : List ℕ, x.sum = n → (∀ i ∈ x, ok i) →
      (x.map (fun i => i-1)).prod ≤ (S x).card ∧
      ∀ i ∈ S x, (b : ℝ) * 248 ^ g * (x.map h).prod ≤ (B i : ℝ)) :
    total wt n ≤ (((univ : Finset (Fin t)).filter (fun i => 0 < B i)).card : ℝ) ∧
    (b : ℝ) * total (fun i => wt i * h i) n ≤ ∑ i, (B i : ℝ) := by
  have hd : Set.PairwiseDisjoint (↑(words n)) S := fun x _ y _ => hs x y
  have hp (x) (hx : x ∈ words n) : 0 < (x.map h).prod := by
    apply List.prod_pos
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact hh i ((mem.mp hx).2 i hi).1
  have size (x) (hx : x ∈ words n) : (x.map wt).prod ≤ ((S x).card : ℝ) := by
    rw [wtProd x (mem.mp hx).2]
    exact_mod_cast (hB x (mem.mp hx).1 (mem.mp hx).2).1
  have val (x) (hx : x ∈ words n) (i) (hi : i ∈ S x) :
      (b : ℝ) * (x.map h).prod ≤ (B i : ℝ) := by
    apply le_trans _ ((hB x (mem.mp hx).1 (mem.mp hx).2).2 i hi)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by norm_num))) (hp x hx).le
  constructor
  · calc
      _ ≤ ∑ x ∈ words n, ((S x).card : ℝ) := sum_le_sum size
      _ = (((words n).biUnion S).card : ℝ) := by rw [card_biUnion hd, Nat.cast_sum]
      _ ≤ _ := by
        apply Nat.cast_le.mpr
        apply card_le_card
        intro i hi
        obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
        have hpos : 0 < (B i : ℝ) :=
          (mul_pos (by exact_mod_cast hb : 0 < (b : ℝ)) (hp x hx)).trans_le (val x hx i hi)
        exact mem_filter.mpr ⟨mem_univ _, by exact_mod_cast hpos⟩
  · calc
      _ ≤ ∑ i ∈ (words n).biUnion S, (B i : ℝ) := by
        rw [sum_biUnion hd, total, mul_sum]
        refine sum_le_sum fun x hx => ?_
        have eq : (x.map (fun i => wt i * h i)).prod = (x.map wt).prod * (x.map h).prod := by
          clear hx
          induction x with
          | nil => simp
          | cons i x ih => simp only [List.map_cons, List.prod_cons, ih]; ring
        rw [eq, mul_left_comm]
        calc
          _ ≤ ((S x).card : ℝ) * (b * (x.map h).prod) :=
            mul_le_mul_of_nonneg_right (size x hx) (mul_nonneg (by positivity) (hp x hx).le)
          _ = ∑ _i ∈ S x, (b : ℝ) * (x.map h).prod := by rw [sum_const, nsmul_eq_mul]
          _ ≤ _ := sum_le_sum (val x hx)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

end
end PcWords



set_option maxHeartbeats 400000 in
theorem pcRoot (w : ℕ → ℝ) (R : ℝ) (hr : 1 ≤ R) (hw : ∀ n, 0 ≤ w n) (h0 : w 0 = 0)
    (hub : ∀ T : ℝ, R < T → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, w n ≤ (n : ℝ) * (C * T ^ n))
    (hl : ∀ᶠ j : ℕ in Filter.atTop, (1:ℝ)/4 ≤ w (3*j+2) / R ^ (3*j+2)) :
    ∃ r : ℝ, R < r ∧ HasSum (fun n : ℕ => w n / r ^ n) 1 ∧
      ∃ T : ℝ, 0 < T ∧ T < r ∧ Summable (fun n : ℕ => w n / T ^ n) := by
  classical
  have hR : 0 < R := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hl
  let f : ℕ → ℕ := fun j => 3 * (N + j) + 2
  have hfi : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    omega
  let S := (Finset.range 5).image f
  let P : ℝ → ℝ := fun t => ∑ n ∈ S, w n * t ^ n
  have hP : Continuous P := by
    unfold P
    exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_id.pow n)
  have hzero : ∀ n : ℕ, w n * (0 : ℝ)^n = 0 := by
    intro n
    by_cases hn : n = 0
    · simp [hn, h0]
    · simp [zero_pow hn]
  have hP0 : P 0 = 0 := Finset.sum_eq_zero fun i _ => hzero i
  have hP1 : 5 / 4 ≤ P R⁻¹ := by
    calc
      (5 : ℝ) / 4 = ∑ _n ∈ S, (1 : ℝ) / 4 := by
        rw [Finset.sum_const, nsmul_eq_mul, show S.card = 5 by
          unfold S
          rw [Finset.card_image_of_injective _ hfi, Finset.card_range]]
        norm_num
      _ ≤ P R⁻¹ := by
        refine Finset.sum_le_sum ?_
        intro n hn
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hn
        simpa only [f, inv_pow, div_eq_mul_inv] using hN (N + j) (by omega)
  obtain ⟨x, hx, hPx⟩ := intermediate_value_Icc (inv_pos.mpr hR).le hP.continuousOn
    (show (6:ℝ)/5 ∈ Set.Icc (P 0) (P R⁻¹) from ⟨by linarith only [hP0], by linarith only [hP1]⟩)
  have hx0 : 0 < x := hx.1.lt_of_ne (by intro h; rw [← h, hP0] at hPx; norm_num at hPx)
  have hx1 : x < R⁻¹ := hx.2.lt_of_ne (by intro h; rw [h] at hPx; linarith only [hP1, hPx])
  obtain ⟨T, hRT, hTx⟩ := exists_between ((lt_inv_comm₀ hx0 hR).1 hx1)
  obtain ⟨C, hC, hCw⟩ := hub T hRT
  have hT : 0 < T := hR.trans hRT
  have hq : ‖T * x‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ T * x)]
    rw [inv_eq_one_div] at hTx
    exact (lt_div_iff₀ hx0).1 hTx
  have hs : Summable (fun n : ℕ => w n * x ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (pow_nonneg hx0.le n))
      (fun n => ?_) ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left C)
    calc
      w n * x ^ n ≤ (n : ℝ) * (C * T ^ n) * x ^ n :=
        mul_le_mul_of_nonneg_right (hCw n) (pow_nonneg hx0.le n)
      _ = _ := by simp only [pow_one, mul_pow]; ring
  let F : ℝ → ℝ := fun y => ∑' n : ℕ, w n * y ^ n
  have hdom (n : ℕ) (y : ℝ) (hy : y ∈ Set.Icc 0 x) : w n * y ^ n ≤ w n * x ^ n :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 n) (hw n)
  have hF : ContinuousOn F (Set.Icc 0 x) := by
    refine continuousOn_tsum (f := fun n : ℕ => fun y : ℝ => w n * y ^ n)
      (fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn) hs ?_
    intro n y hy
    rw [Real.norm_of_nonneg (mul_nonneg (hw n) (pow_nonneg hy.1 n))]
    exact hdom n y hy
  have hF0 : F 0 = 0 := by simp [F, hzero]
  have hFx : 1 < F x := by
    refine lt_of_lt_of_le (show 1 < P x by linarith only [hPx]) ?_
    exact hs.sum_le_tsum S (fun n _ => mul_nonneg (hw n) (pow_nonneg hx0.le n))
  obtain ⟨y, hy, hFy⟩ := intermediate_value_Icc hx0.le hF
    (show (1 : ℝ) ∈ Set.Icc (F 0) (F x) from ⟨by linarith only [hF0], hFx.le⟩)
  have hy0 : 0 < y := hy.1.lt_of_ne (by intro h; rw [← h, hF0] at hFy; norm_num at hFy)
  have hy1 : y < x := hy.2.lt_of_ne (by intro h; rw [h] at hFy; linarith only [hFy, hFx])
  have hsy : Summable (fun n : ℕ => w n * y ^ n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hw n) (pow_nonneg hy0.le n))
      (fun n => hdom n y hy) hs
  refine ⟨y⁻¹, (lt_inv_comm₀ hy0 hR).1 (hy1.trans hx1), ?_, x⁻¹,
    inv_pos.mpr hx0, (inv_lt_inv₀ hx0 hy0).2 hy1, ?_⟩
  · have h : HasSum (fun n : ℕ => w n * y ^ n) 1 := by
      rw [← hFy]
      exact hsy.hasSum
    simpa only [div_eq_mul_inv, inv_pow, inv_inv] using h
  · simpa only [div_eq_mul_inv, inv_pow, inv_inv] using hs






private theorem pcRtail (p q : ℕ → ℝ) (r Q : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hpq : ∀ i, p i = q i * r ^ i)
    (hs : HasSum p 1) (ht : HasSum q Q) (n : ℕ) :
    1 ≤ (∑ i ∈ Finset.range (n-1), p i) + r^n * (Q / r^2) := by
  let s := Finset.range (n-1)
  let a (i : ℕ) := if i ∈ s then p i else 0
  have ha : HasSum a (∑ i ∈ s, p i) := by
    have h : HasSum a (∑ i ∈ s, a i) := hasSum_sum_of_ne_finset_zero fun i hi => if_neg hi
    rwa [Finset.sum_congr (s₂ := s) rfl (show ∀ i ∈ s, a i = p i from fun i hi => if_pos hi)] at h
  rw [show r^n * (Q / r^2) = r^n / r^2 * Q by ring]
  refine hasSum_le ?_ hs (ha.add (ht.mul_left (r^n / r^2)))
  intro i
  change p i ≤ a i + r^n / r^2 * q i
  by_cases hi : i ∈ s
  · rw [show a i = p i from if_pos hi]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hq i))
  rw [show a i = 0 from if_neg hi, zero_add, hpq, mul_comm (q i)]
  apply mul_le_mul_of_nonneg_right _ (hq i)
  apply (le_div_iff₀ (by positivity : 0 < r^2)).mpr
  rw [← pow_add]
  have : n ≤ i+2 := by simp [s] at hi; omega
  exact pow_le_pow_of_le_one hr.le hr1 this

private theorem pcRpos (w u : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (h2 : 0 < w 2)
    (h3 : 0 < w 3) (hu : ∀ n, 0 ≤ u n) (hu0 : u 0 = 1)
    (recU : ∀ n : ℕ, 0 < n → (∑ i ∈ Finset.Icc 1 n, w i * u (n - i)) ≤ u n) :
    ∀ n, 2 ≤ n → 0 < u n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have step (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (h : 0 < w j * u (n-j)) : 0 < u n :=
      h.trans_le ((Finset.single_le_sum (f := fun i => w i * u (n-i))
        (fun i _ => mul_nonneg (hw i) (hu _)) hj).trans (recU n (by omega)))
    by_cases h : n ≤ 3
    · apply step n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [Nat.sub_self, hu0, mul_one]
      rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> assumption
    exact step 2 (Finset.mem_Icc.mpr ⟨by omega, hn⟩) (mul_pos h2 (ih (n-2) (by omega) (by omega)))

private theorem pcRpow (x : ℝ) (hx : 0 < x) (w : ℕ → ℝ) {i n : ℕ} (hi : i ≤ n) :
    x^n * (w i / x^i) = w i * x^(n-i) := by
  rw [← Nat.add_sub_of_le hi, pow_add]
  rw [Nat.add_sub_cancel_left]
  field_simp

set_option maxHeartbeats 400000 in
theorem pcRenew (w : ℕ → ℝ) (R : ℝ) (hr : 0 < R) (hw : ∀ n, 0 ≤ w n) (h0 : w 0 = 0)
    (h2 : 0 < w 2) (h3 : 0 < w 3) (hs : HasSum (fun n : ℕ => w n / R ^ n) 1)
    (he : ∃ T : ℝ, 0 < T ∧ T < R ∧ Summable (fun n : ℕ => w n / T ^ n))
    (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hu0 : u 0 = 1)
    (recU : ∀ n : ℕ, 0 < n → (∑ i ∈ Finset.Icc 1 n, w i * u (n - i)) ≤ u n) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → c * R ^ n ≤ u n := by
  obtain ⟨T,hT,hTR,ht⟩ := he
  let p (i : ℕ) := w i / R^i
  let q (i : ℕ) := w i / T^i
  let r := T / R
  let Q := ∑' i, q i
  have hq : ∀ i, 0 ≤ q i := fun i => div_nonneg (hw i) (pow_pos hT _).le
  have hp : ∀ i, 0 ≤ p i := fun i => div_nonneg (hw i) (pow_pos hr _).le
  have hr0 : 0 < r := div_pos hT hr
  have hr1 : r < 1 := (div_lt_one hr).mpr hTR
  have hpq (i : ℕ) : p i = q i * r^i := by
    dsimp only [p, q, r]
    rw [div_pow]
    field_simp
  have ht' : HasSum q Q := ht.hasSum
  have hQ : 1 < Q := by
    refine hasSum_lt (f := p) (i := 2) ?_ ?_ hs ht'
    · intro i
      rw [hpq]
      exact mul_le_of_le_one_right (hq i) (pow_le_one₀ hr0.le hr1.le)
    exact div_lt_div_of_pos_left h2 (pow_pos hT _) (pow_lt_pow_left₀ hTR hT.le (by decide))
  obtain ⟨N,hN⟩ := (ht'.tendsto_sum_nat.eventually (lt_mem_nhds hQ)).exists
  let D := (∑ i ∈ Finset.range N, q i) - 1
  have hD : 0 < D := sub_pos.mpr hN
  let A := (Q / r^2) / D
  have hA : 0 < A := by unfold A; positivity
  have hAD : A * D = Q / r^2 := div_mul_cancel₀ _ hD.ne'
  let F (n : ℕ) := R^n + A * T^n
  have hf (n : ℕ) : 0 < F n := by unfold F; positivity
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image (Finset.Icc 2 (N+2))
    (fun n => u n / F n) ⟨2,Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let c := u m / F m
  have hc : 0 < c := div_pos (pcRpos w u hw h2 h3 hu hu0 recU m (Finset.mem_Icc.mp hm).1) (hf _)
  refine ⟨c, hc, ?_⟩
  have all : ∀ n, 2 ≤ n → c * F n ≤ u n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      by_cases h : n ≤ N+2
      · exact (le_div_iff₀ (hf n)).mp (hmin n (Finset.mem_Icc.mpr ⟨hn,h⟩))
      let s := Finset.range (n-1)
      have ha : 1 + D ≤ ∑ i ∈ s, q i := by
        rw [show 1 + D = ∑ i ∈ Finset.range N, q i by unfold D; ring]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hq i)
      have hb := mul_le_mul_of_nonneg_left (pcRtail p q r Q hr0 hr1.le hp hq hpq hs ht' n) (pow_pos hr n).le
      rw [mul_one, mul_add, ← mul_assoc (R^n) (r^n), ← mul_pow,
        show R*r = T by unfold r; field_simp, ← hAD] at hb
      have hupp : F n ≤ R^n * (∑ i ∈ s, p i) + (A*T^n) * (∑ i ∈ s, q i) := by
        have hc' := mul_le_mul_of_nonneg_left ha (show 0 ≤ A*T^n by positivity)
        unfold F
        unfold s at hc' ⊢
        linarith only [hb,hc']
      have hsum : (∑ i ∈ s, w i * u (n - i)) ≤ u n := by
        rw [← Finset.sum_erase s (f := fun i => w i * u (n-i)) (a := 0) (by simp [h0])]
        refine le_trans ?_ (recU n (by omega))
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => mul_nonneg (hw i) (hu _))
        intro i hi
        simp [s] at hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      apply le_trans (mul_le_mul_of_nonneg_left hupp hc.le)
      apply le_trans _ hsum
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i < n - 1 := Finset.mem_range.mp hi
      by_cases h0i : i = 0
      · simp [p, q, h0i, h0]
      have hle : i ≤ n := by omega
      unfold p q
      rw [pcRpow R hr w hle, mul_assoc A (T^n), pcRpow T hT w hle]
      convert mul_le_mul_of_nonneg_left (ih (n-i) (by omega) (by omega)) (hw i) using 1
      unfold F
      ring
  intro n hn
  exact (mul_le_mul_of_nonneg_left (show R^n ≤ F n from le_add_of_nonneg_right (by positivity)) hc.le).trans (all n hn)



open PowerSeries in
noncomputable def pcUVal (q : ℝ) (N : ℕ) (f : PowerSeries ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N+1), |coeff i f| * q^i

theorem pcUnonneg {q : ℝ} (hq : 0 ≤ q) (N : ℕ) (f : PowerSeries ℝ) :
    0 ≤ pcUVal q N f := by
  unfold pcUVal
  exact Finset.sum_nonneg fun i _ => by positivity

open PowerSeries in
theorem pcUshift {q : ℝ} (hq : 0 ≤ q) (N d : ℕ) (f : PowerSeries ℝ) :
    pcUVal q N (f * X^d) ≤ pcUVal q N f * q^d := by
  unfold pcUVal
  calc
    _ ≤ ∑ i ∈ Finset.range (d + (N+1)), |coeff i (f * X^d)| * q^i := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun i _ _ => by positivity)
    _ = _ := by
      rw [Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range d)
          (fun i hi => by simp [coeff_mul_X_pow', not_le.mpr (Finset.mem_range.mp hi)]),
          zero_add, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Nat.add_comm d i, coeff_mul_X_pow, pow_add, mul_assoc]

open PowerSeries in
theorem pcUplus {q : ℝ} (hq : 0 ≤ q) (N d : ℕ) (f g : PowerSeries ℝ) :
    pcUVal q N (f + g * X^d) ≤ pcUVal q N f + pcUVal q N g * q^d := by
  refine le_trans ?_ (add_le_add_right (pcUshift hq N d g) _)
  unfold pcUVal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hq _)

open PowerSeries in
theorem pcUstep {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (N d : ℕ) (hd : 0 < d)
    (f g : PowerSeries ℝ) (hg : g = 1 + X^d ∨ g = (1-X^d)⁻¹ ∨ g = 1) :
    pcUVal q N (f*g) ≤ pcUVal q N f * Real.exp (2 * q^d) := by
  have hv := pcUnonneg hq N f
  have hp := pow_nonneg hq d
  have hsmall : q ^ d ≤ 1 / 2 :=
    (pow_le_of_le_one hq (by linarith) hd.ne').trans hq'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*q^d)) hv)
  rcases hg with rfl|rfl|rfl
  · rw [mul_add, mul_one]
    exact (pcUplus hq N d f f).trans (by nlinarith)
  · let G := f * (1-X^d)⁻¹
    have hc : constantCoeff (1-X^d : PowerSeries ℝ) ≠ 0 := by
      simp [map_pow, hd.ne']
    have hG : G = f + G * X^d := by
      apply sub_eq_iff_eq_add.mp
      exact (show G - G * X^d = f by
        calc
          _ = G * (1-X^d) := by ring
          _ = f := by unfold G; rw [mul_assoc, PowerSeries.inv_mul_cancel _ hc, mul_one])
    have he : pcUVal q N G ≤ pcUVal q N f + pcUVal q N G * q^d :=
      (congrArg (pcUVal q N) hG).le.trans (pcUplus hq N d f G)
    have hh : pcUVal q N G ≤ 2 * pcUVal q N f := by
      nlinarith [mul_le_mul_of_nonneg_left hsmall (pcUnonneg hq N G)]
    exact he.trans (by nlinarith [mul_le_mul_of_nonneg_right hh hp])
  · rw [mul_one]
    nlinarith

open PowerSeries in
theorem pcUpow {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (N d : ℕ) (hd : 0 < d)
    (f g : PowerSeries ℝ) (hg : g = 1 + X^d ∨ g = (1-X^d)⁻¹ ∨ g = 1) (k : ℕ) :
    pcUVal q N (f*g^k) ≤ pcUVal q N f * Real.exp ((k:ℝ) * (2 * q^d)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Nat.cast_succ, add_mul, one_mul, Real.exp_add, ← mul_assoc]
    exact (pcUstep hq hq' N d hd (f * g^k) g hg).trans
      (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)

open PowerSeries in
theorem pcUprod {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (N : ℕ) (L : ℕ → ℕ)
    (S : Finset ℕ) (hS : ∀ d ∈ S, 0 < d) :
    pcUVal q N (∏ d ∈ S, if 3 ∣ d then 1 else if d % 2 = 1 then
      (1 + X^d) ^ (L d) else ((1-X^d)⁻¹) ^ (L d)) ≤
     Real.exp (∑ d ∈ S, (L d:ℝ) * (2 * q^d)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp [pcUVal, coeff_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  | @insert d S hd ih =>
    have hd' := hS d (Finset.mem_insert_self d S)
    specialize ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
    let g : PowerSeries ℝ := if 3 ∣ d then 1 else if d % 2 = 1 then 1+X^d else (1-X^d)⁻¹
    have hg : g = 1 + X^d ∨ g = (1-X^d)⁻¹ ∨ g = 1 := by unfold g; split_ifs <;> simp
    have he : (if 3 ∣ d then (1 : PowerSeries ℝ) else if d % 2 = 1 then
        (1 + X^d) ^ (L d) else ((1-X^d)⁻¹) ^ (L d)) = g ^ (L d) := by
      unfold g
      split_ifs <;> simp
    rw [Finset.prod_insert hd, Finset.sum_insert hd, he,
      mul_comm (g ^ (L d)), add_comm ((L d : ℝ) * (2 * q^d)), Real.exp_add]
    exact (pcUpow hq hq' N d hd' _ g hg (L d)).trans
      (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)

theorem pcUsum (R : ℝ) (L : ℕ → ℕ) (hR : 15 ≤ R)
    (hL : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (L n : ℝ) / R ^ n)
      Filter.atTop (nhds (1 : ℝ))) (T : ℝ) (hT : R < T) :
    Summable (fun d : ℕ => (L d : ℝ) * (2 * (T⁻¹)^d)) := by
  have hr : 0 < R := by linarith
  have ht : 0 < T := hr.trans hT
  have hg := summable_geometric_of_lt_one (show 0 ≤ R / T by positivity)
    ((div_lt_one ht).mpr hT)
  refine (hg.mul_left 4).of_norm_bounded_eventually_nat ?_
  filter_upwards [hL.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    Filter.eventually_ge_atTop 1] with d hd hd'
  change (d : ℝ) * (L d : ℝ) / R ^ d < 2 at hd
  have hdl : (L d : ℝ) ≤ 2 * R ^ d :=
    (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ d by exact_mod_cast hd')).trans
      ((div_lt_iff₀ (pow_pos hr d)).mp hd).le
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * R ^ d) * (2 * (T⁻¹)^d) := by gcongr
    _ = 4 * (R/T)^d := by rw [div_eq_mul_inv, mul_pow]; ring

theorem pcUpper (R : ℝ) (L : ℕ → ℕ) (hR : 15 ≤ R)
    (hL : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (L n : ℝ) / R ^ n)
      Filter.atTop (nhds (1 : ℝ))) :
      let X := (PowerSeries.X : PowerSeries ℝ)
      let h := fun n : ℕ =>
        PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n, if 3 ∣ d then 1 else
          if d % 2 = 1 then (1 + X ^ d) ^ (L d) else ((1 - X ^ d)⁻¹) ^ (L d))
      ∀ T : ℝ, R < T → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, h n ≤ C * T ^ n := by
  intro X h T hT
  have ht : 0 < T := by linarith
  have hq : 0 ≤ T⁻¹ := by positivity
  have hq' : T⁻¹ ≤ 1 / 2 := by rw [← one_div]; gcongr; linarith
  let u := fun d : ℕ => (L d : ℝ) * (2 * (T⁻¹)^d)
  have hs : Summable u := pcUsum R L hR hL T hT
  refine ⟨Real.exp (∑' i : ℕ, u i), Real.exp_pos _, ?_⟩
  intro n
  let F : PowerSeries ℝ := ∏ d ∈ Finset.Icc 1 n, if 3 ∣ d then 1 else
    if d % 2 = 1 then (1 + X ^ d) ^ (L d) else ((1 - X ^ d)⁻¹) ^ (L d)
  have hv : pcUVal T⁻¹ n F ≤ Real.exp (∑' i : ℕ, u i) := by
    refine (pcUprod hq hq' n L (Finset.Icc 1 n) (fun d hd => (Finset.mem_Icc.mp hd).1)).trans ?_
    apply Real.exp_le_exp.mpr
    exact hs.sum_le_tsum _ (fun i _ => by positivity)
  apply (div_le_iff₀ (pow_pos ht n)).mp
  rw [div_eq_mul_inv, ← inv_pow]
  change PowerSeries.coeff n F * (T⁻¹)^n ≤ _
  refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hq n)) ?_
  refine le_trans ?_ hv
  unfold pcUVal
  exact Finset.single_le_sum (f := fun i => |PowerSeries.coeff i F| * (T⁻¹)^i)
    (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))


open PcWords Filter
set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.PencilCompositionGrowth : (by
  classical
  exact
    ∀ (g : ℕ) (R : ℝ) (L : ℕ → ℕ),
      1 < g → 15 ≤ R → (∀ n : ℕ, 0 < n → 0 < L n) →
      Filter.Tendsto (fun n : ℕ => (n : ℝ) * (L n : ℝ) / R ^ n)
        Filter.atTop (nhds (1 : ℝ)) →
      let X := (PowerSeries.X : PowerSeries ℝ)
      let h := fun n : ℕ =>
        PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n, if 3 ∣ d then 1 else
          if d % 2 = 1 then (1 + X ^ d) ^ (L d) else ((1 - X ^ d)⁻¹) ^ (L d))
      let I := fun n : ℕ => 2 ≤ n ∧ n % 3 ≠ 1
      let w := fun n : ℕ => if I n then ((n - 1 : ℕ) : ℝ) else 0
      ∃ R₀ R₁ : ℝ, 1 < R₀ ∧ R < R₁ ∧
        HasSum (fun n : ℕ => w n / R₀ ^ n) 1 ∧
        HasSum (fun n : ℕ => w n * h n / R₁ ^ n) 1 ∧
        (∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
          ∀ (b t : ℕ) (B : Fin t → ℕ) (S : List ℕ → Finset (Fin t)),
          0 < b → (∀ x y, x ≠ y → Disjoint (S x) (S y)) →
          (∀ x : List ℕ, x.sum = m - g → (∀ n ∈ x, I n) →
            (x.map (fun n => n - 1)).prod ≤ (S x).card ∧
            ∀ i ∈ S x, (b : ℝ) * 248 ^ g * (x.map h).prod ≤ (B i : ℝ)) →
          c * R₀ ^ m ≤ (((Finset.univ : Finset (Fin t)).filter
            (fun i => 0 < B i)).card : ℝ) ∧
          (b : ℝ) * c * R₁ ^ m ≤ ∑ i : Fin t, (B i : ℝ))) := by
  classical
  intro g R L hg hR hL ht X h I w
  have he : w = wt := by
    funext n
    unfold w wt
    by_cases hi : I n
    · rw [if_pos hi, if_pos (show ok n from hi)]
    · rw [if_neg hi, if_neg (show ¬ ok n from hi)]
  rw [he]
  have hl : (∀ n, 0 ≤ h n) ∧ (∀ n, 2 ≤ n → 0 < h n) ∧
      (∀ j : ℕ, (L (3*j+2) : ℝ) ≤ h (3*j+2)) := PcLow.lower L hL
  obtain ⟨hN,hP,hJ⟩ := hl
  have wn (n : ℕ) : 0 ≤ wt n := by unfold wt; split <;> positivity
  have wz (n : ℕ) (hn : ¬ ok n) : wt n = 0 := if_neg hn
  have w0 := wz 0 (by unfold ok; omega)
  have w2 : 0 < wt 2 := by norm_num [wt,ok]
  have w3 : 0 < wt 3 := by norm_num [wt,ok]
  have wl (n : ℕ) : wt n ≤ n := by
    unfold wt
    split
    · exact_mod_cast Nat.sub_le n 1
    · positivity
  have wj (j : ℕ) : wt (3*j+2) = ((3*j+2 : ℕ) : ℝ) - 1 := by
    rw [wt, if_pos (show ok (3*j+2) by unfold ok; omega), Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨r₀,hr₀,hs₀,he₀⟩ := pcRoot wt 1 le_rfl wn w0
    (by
      intro T hT
      refine ⟨1, one_pos, fun n => (wl n).trans ?_⟩
      rw [one_mul]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hT.le))
    (by
      apply Filter.Eventually.of_forall
      intro j
      rw [wj, one_pow, div_one]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j])
  let v := fun n => wt n * h n
  have vn (n : ℕ) : 0 ≤ v n := mul_nonneg (wn n) (hN n)
  have vz (n : ℕ) (hn : ¬ ok n) : v n = 0 := by simp only [v,wz n hn,zero_mul]
  have v0 : v 0 = 0 := by simp only [v,w0,zero_mul]
  have v2 : 0 < v 2 := mul_pos w2 (hP _ le_rfl)
  have v3 : 0 < v 3 := mul_pos w3 (hP _ (by decide))
  have hvr : ∀ᶠ j : ℕ in Filter.atTop, (1:ℝ)/4 ≤ v (3*j+2) / R ^ (3*j+2) := by
    obtain ⟨N,hNN⟩ := Filter.eventually_atTop.mp (ht.eventually
      (Ioi_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)))
    refine Filter.eventually_atTop.mpr ⟨N, fun j hj => ?_⟩
    have ha : (1:ℝ)/2 < ((3*j+2 : ℕ) : ℝ) * (L (3*j+2) : ℝ) / R ^ (3*j+2) :=
      hNN (3*j+2) (by omega)
    have hp : 0 < R ^ (3*j+2) := pow_pos (by linarith) _
    rw [le_div_iff₀ hp]
    rw [lt_div_iff₀ hp] at ha
    unfold v
    rw [wj]
    have h2 : (2:ℝ) ≤ ((3*j+2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 3*j+2 by omega)
    apply le_trans _ (mul_le_mul_of_nonneg_left (hJ j) (sub_nonneg.mpr (by linarith)))
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (Nat.cast_nonneg (α := ℝ) (L (3*j+2)))]
  obtain ⟨r₁,hr₁,hs₁,he₁⟩ := pcRoot v R (by linarith) vn v0
    (by
      intro T hT
      obtain ⟨C,hC,hU⟩ := pcUpper R L hR ht T hT
      exact ⟨C,hC,fun n => mul_le_mul (wl n) (hU n) (hN n) (Nat.cast_nonneg n)⟩) hvr
  have rp₀ : 0 < r₀ := by linarith
  have rp₁ : 0 < r₁ := by linarith
  obtain ⟨c₀,hc₀,hb₀⟩ := pcRenew wt r₀ rp₀ wn w0 w2 w3 hs₀ he₀
    (total wt) (posTotal wt wn) (zeroTotal wt) (nextTotal wt wn wz)
  obtain ⟨c₁,hc₁,hb₁⟩ := pcRenew v r₁ rp₁ vn v0 v2 v3 hs₁ he₁
    (total v) (posTotal v vn) (zeroTotal v) (nextTotal v vn vz)
  let c := min (c₀ / r₀ ^ g) (c₁ / r₁ ^ g)
  refine ⟨r₀,r₁,hr₀,hr₁,hs₀,hs₁,c,lt_min (by positivity) (by positivity),g+2,?_⟩
  intro m hm b t B S hb hS hB
  have fac (r k : ℝ) (hr : 0 < r) (hk : c ≤ k / r ^ g) :
      c * r ^ m ≤ k * r ^ (m-g) := by
    calc
      _ = c * r ^ g * r ^ (m-g) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : g ≤ m)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos hr _)).mp hk) (by positivity)
  obtain ⟨e₀,e₁⟩ := bounds g (m-g) b t B S h hP hb hS hB
  constructor
  · exact (fac r₀ c₀ rp₀ (min_le_left _ _)).trans ((hb₀ _ (by omega)).trans e₀)
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      ((fac r₁ c₁ rp₁ (min_le_right _ _)).trans (hb₁ (m-g) (by omega)))
      (Nat.cast_nonneg b)).trans e₁


