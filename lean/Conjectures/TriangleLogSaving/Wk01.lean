import Mathlib

namespace DyadicSelection
open Finset
noncomputable section

def I (m : ℕ) := Icc 1 (2^m : ℕ)
def J (m : ℕ) := range (m+1)
def ok (m K : ℕ) (y : ℕ → ℕ → ℕ) :=
  ∀ j ∈ J m, (∀ x ∈ I m, x - 2^j ≤ y j x ∧ y j x ≤ x) ∧
    (∀ a : ℕ, ((I m).filter fun x => y j x = a).card ≤ K)
def A (m : ℕ) (F : ℕ → ℝ) (j : ℕ) :=
  (∑ x ∈ I m, (F x - F (x - 2^j))^2) / (2:ℝ)^j
def B (m : ℕ) (F : ℕ → ℝ) (y : ℕ → ℕ → ℕ) (j : ℕ) :=
  (∑ x ∈ I m, (F x - F (y j x))^2) / (2:ℝ)^j
def M (F : ℕ → ℝ) (i x : ℕ) := (∑ t ∈ range (2^i), F (x-t)) / (2:ℝ)^i
def wt (k d : ℕ) := (3/4:ℝ)^(d-k)
def tent (c i x : ℕ) := max 0 (1 - |(x:ℝ)-c|/(2:ℝ)^i)
def peak (k x : ℕ) := ∑ i ∈ range (k-1), tent (2^(k-1)) i x

end
end DyadicSelection

namespace DyadicSelection
open Finset
noncomputable section

private lemma wkStepPoint (F : ℕ → ℝ) (i a : ℕ) :
    (2:ℝ)^i * (M F i a - M F (i+1) a)^2 ≤
      ∑ t ∈ range (2^i), (F (a-t) - F ((a-t)-2^i))^2 := by
  let f := fun t => F (a-t) - F ((a-t)-2^i)
  have he : 2 * (2:ℝ)^i * (M F i a - M F (i+1) a) = ∑ t ∈ range (2^i), f t := by
    have hs (t : ℕ) : a - (2^i + t) = (a-t)-2^i := by omega
    dsimp only [M, f]
    rw [pow_succ (2:ℕ), Nat.mul_two, sum_range_add, pow_succ (2:ℝ), sum_sub_distrib]
    simp_rw [hs]
    field_simp
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := range (2^i)) (f := f)
  rw [← he, card_range] at hcs
  push_cast at hcs
  change _ ≤ ∑ t ∈ range (2^i), f t ^ 2
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^i by positivity)
  nlinarith only [hcs, sq_nonneg ((2:ℝ)^i * (M F i a - M F (i+1) a))]

private lemma wkStepWindow {m : ℕ} (g : ℕ → ℝ) (hg : g 0 = 0) (i a : ℕ) (ha : a ≤ 2^m) :
    (∑ t ∈ range (2^i), g (a-t)) =
      ∑ u ∈ I m, if a ∈ Ico u (u+2^i) then g u else 0 := by
  rw [← sum_filter]
  calc
    _ = ∑ t ∈ (range (2^i)).filter (· < a), g (a-t) := by
      symm
      refine sum_subset (filter_subset _ _) fun t ht hta => ?_
      have h : ¬ t < a := fun h => hta (mem_filter.mpr ⟨ht,h⟩)
      rw [Nat.sub_eq_zero_of_le (le_of_not_gt h), hg]
    _ = _ := by
      refine sum_bij' (fun t _ => a-t) (fun u _ => a-u) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
      all_goals
        simp only [I, mem_range, mem_filter, mem_Icc, mem_Ico]
        intros
        omega

private lemma wkStepCount {m k j i : ℕ} (z : ℕ → ℕ)
    (hnear : ∀ x ∈ I m, x - 2^j ≤ z x ∧ z x ≤ x)
    (hcount : ∀ a : ℕ, ((I m).filter fun x => z x = a).card ≤ 2^k)
    (hi : i < j) (u : ℕ) :
    (((I m).filter fun x => z x ∈ Ico u (u+2^i)).card : ℝ) ≤
      2 * wt k (j-i)^2 * (2:ℝ)^j := by
  let S := (I m).filter fun x => z x ∈ Ico u (u+2^i)
  by_cases hj : j ≤ i+k
  · have hsub : S ⊆ Ico u (u+2^i+2^j) := by
      intro x hx
      obtain ⟨hx, hz⟩ := mem_filter.mp hx
      obtain ⟨hz₁, hz₂⟩ := mem_Ico.mp hz
      obtain ⟨hl, hu⟩ := hnear x hx
      rw [mem_Ico]
      omega
    have hcard : S.card ≤ 2*2^j := by
      have hc := card_le_card hsub
      rw [Nat.card_Ico] at hc
      have : 2^i ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide) hi.le
      omega
    rw [wt, show j-i-k = 0 from by omega, pow_zero, one_pow, mul_one]
    exact_mod_cast hcard
  · have hcard : S.card ≤ 2^i * 2^k := by
      dsimp only [S]
      rw [← sum_card_fiberwise_eq_card_filter]
      calc
        _ ≤ ∑ _a ∈ Ico u (u+2^i), (2:ℕ)^k := sum_le_sum fun x _ => hcount x
        _ = _ := by simp
    have hp : (2:ℝ)^i * 2^k = (1/2:ℝ)^(j-i-k) * 2^j := by
      rw [div_pow, one_pow]
      field_simp
      rw [← pow_add, ← pow_add, show i+k+(j-i-k) = j from by omega]
    calc
      _ ≤ (2:ℝ)^i * 2^k := by exact_mod_cast hcard
      _ = _ := hp
      _ ≤ wt k (j-i)^2 * (2:ℝ)^j := by
        rw [wt, ← pow_mul, Nat.mul_comm _ 2, pow_mul]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem avgStep {m k j i : ℕ} (F : ℕ → ℝ) (z : ℕ → ℕ)
    (hnear : ∀ x ∈ I m, x - 2^j ≤ z x ∧ z x ≤ x)
    (hcount : ∀ a : ℕ, ((I m).filter fun x => z x = a).card ≤ 2^k)
    (hi : i < j) :
    (∑ x ∈ I m, (M F i (z x) - M F (i+1) (z x))^2) / (2:ℝ)^j ≤
      2 * wt k (j-i)^2 * A m F i := by
  let g := fun u : ℕ => (F u - F (u-2^i))^2
  have hg : g 0 = 0 := by simp [g]
  have hx (x : ℕ) (hx : x ∈ I m) :
      (2:ℝ)^i * (M F i (z x) - M F (i+1) (z x))^2 ≤
        ∑ u ∈ I m, if z x ∈ Ico u (u+2^i) then g u else 0 := by
    have hz := (hnear x hx).2.trans (mem_Icc.mp hx).2
    exact (wkStepPoint F i (z x)).trans_eq (wkStepWindow g hg i (z x) hz)
  have hb : (2:ℝ)^i * (∑ x ∈ I m, (M F i (z x) - M F (i+1) (z x))^2) ≤
      (2 * wt k (j-i)^2 * (2:ℝ)^j) * ∑ u ∈ I m, g u := by
    rw [mul_sum]
    refine (sum_le_sum hx).trans ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (wkStepCount z hnear hcount hi u) (sq_nonneg _)
  rw [div_le_iff₀ (by positivity), A, ← mul_div_assoc, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity), mul_comm _ ((2:ℝ)^i), mul_right_comm]
  exact hb

end
end DyadicSelection

namespace DyadicSelection
open Finset
noncomputable section

private lemma wkBpos (k d : ℕ) : 0 < wt k d := by
  unfold wt
  positivity

private lemma wkBmass (k n : ℕ) : (∑ d ∈ J n, wt k d) ≤ (k : ℝ) + 4 := by
  let u := fun i : ℕ => ((k-i : ℕ) : ℝ) + 4 * wt k i
  have hdiff (i : ℕ) : wt k i = u i - u (i+1) := by
    dsimp only [u, wt]
    by_cases h : i < k
    · rw [Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le h,
        show k-i = k-(i+1)+1 by omega, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Nat.sub_eq_zero_of_le (show k ≤ i by omega),
        Nat.sub_eq_zero_of_le (show k ≤ i+1 by omega),
        show i+1-k = i-k+1 by omega, pow_succ, Nat.cast_zero]
      ring
  have hu : 0 ≤ u (n+1) := add_nonneg (by positivity)
    (mul_nonneg (by norm_num) (wkBpos _ _).le)
  have hu0 : u 0 = (k:ℝ) + 4 := by simp [u, wt]
  calc
    _ = ∑ i ∈ range (n+1), (u i - u (i+1)) := sum_congr rfl (fun i _ => hdiff i)
    _ = u 0 - u (n+1) := sum_range_sub' _ _
    _ ≤ _ := by rw [hu0]; exact sub_le_self _ hu

private lemma wkBreflect (j : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ J j, f (j-i)) = ∑ d ∈ J j, f d := by
  simpa only [J, Nat.add_sub_cancel] using sum_range_reflect f (j+1)

private lemma wkBscale {m k j : ℕ} (F : ℕ → ℝ) (y : ℕ → ℕ → ℕ)
    (p : ℕ → ℕ → ℝ)
    (hsplit : ∀ x ∈ I m, F x - F (y j x) = ∑ i ∈ J j, p i x)
    (hpiece : ∀ i ∈ J j,
        (∑ x ∈ I m, (p i x)^2) / (2:ℝ)^j ≤ 8 * wt k (j-i)^2 * A m F i) :
    B m F y j ≤ ((k:ℝ)+4) * 8 * ∑ d ∈ J j, wt k d * A m F (j-d) := by
  have hw : 0 < ∑ i ∈ J j, wt k (j-i) :=
    sum_pos (fun i _ => wkBpos k (j-i)) ⟨0, mem_range.mpr (by omega)⟩
  have hm : (∑ i ∈ J j, wt k (j-i)) ≤ (k : ℝ)+4 := by
    rw [wkBreflect j (wt k)]
    exact wkBmass _ _
  have hx (x : ℕ) (h : x ∈ I m) :
      (F x - F (y j x))^2 ≤ ((k:ℝ)+4) * ∑ i ∈ J j, (p i x)^2 / wt k (j-i) := by
    rw [hsplit x h]
    have hh := sq_sum_div_le_sum_sq_div (J j) (fun i => p i x)
      (g := fun i => wt k (j-i)) (fun _ _ => wkBpos _ _)
    apply ((div_le_iff₀ hw).mp hh).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hm
      (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (wkBpos _ _).le)
  have hp (i : ℕ) (hi : i ∈ J j) :
      (∑ x ∈ I m, (p i x)^2 / wt k (j-i)) / (2:ℝ)^j ≤
        8 * (wt k (j-i) * A m F i) := by
    rw [← sum_div, div_right_comm, div_le_iff₀ (wkBpos _ _)]
    exact (hpiece i hi).trans_eq (by ring)
  unfold B
  calc
    _ ≤ (∑ x ∈ I m, ((k:ℝ)+4) * ∑ i ∈ J j, (p i x)^2 / wt k (j-i)) / (2:ℝ)^j :=
      div_le_div_of_nonneg_right (sum_le_sum hx) (by positivity)
    _ = ((k:ℝ)+4) * ∑ i ∈ J j, (∑ x ∈ I m, (p i x)^2 / wt k (j-i)) / (2:ℝ)^j := by
      rw [← mul_sum, sum_comm, mul_div_assoc, sum_div]
    _ ≤ ((k:ℝ)+4) * ∑ i ∈ J j, 8 * (wt k (j-i) * A m F i) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hp) (by positivity)
    _ = _ := by
      rw [← mul_sum, ← mul_assoc, ← wkBreflect j (fun d => wt k d * A m F (j-d))]
      apply congrArg (((k:ℝ)+4) * 8 * ·)
      exact sum_congr rfl fun i hi => by
        have hh := mem_range.mp hi
        rw [show j - (j-i) = i by omega]

theorem majorization {m k : ℕ} (hk : 2 ≤ k) (F : ℕ → ℝ)
    (y : ℕ → ℕ → ℕ) (p : ℕ → ℕ → ℕ → ℝ)
    (hsplit : ∀ j ∈ J m, ∀ x ∈ I m, F x - F (y j x) = ∑ i ∈ J j, p j i x)
    (hpiece : ∀ j ∈ J m, ∀ i ∈ J j,
        (∑ x ∈ I m, (p j i x)^2) / (2:ℝ)^j ≤ 8 * wt k (j-i)^2 * A m F i)
    (S : Finset ℕ) (hS : S ⊆ J m) :
    ∃ R : Finset ℕ, R ⊆ J m ∧ R.card = S.card ∧
      (∑ j ∈ S, B m F y j) ≤ 1000*(k:ℝ)^2*(∑ j ∈ R, A m F j) := by
  obtain ⟨R,hR,hmax⟩ := exists_max_image ((J m).powersetCard S.card)
    (fun T => ∑ i ∈ T, A m F i) ⟨S, mem_powersetCard.mpr ⟨hS,rfl⟩⟩
  obtain ⟨hRsub,hReq⟩ := mem_powersetCard.mp hR
  refine ⟨R,hRsub,hReq,?_⟩
  have ha (i : ℕ) : 0 ≤ A m F i :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have har : 0 ≤ ∑ i ∈ R, A m F i := sum_nonneg fun _ _ => ha _
  have hlag (d : ℕ) : (∑ j ∈ S with d ≤ j, A m F (j-d)) ≤ ∑ i ∈ R, A m F i := by
    let T := S.filter fun j => d ≤ j
    let f := fun j : ℕ => j-d
    have hf : Set.InjOn f ↑T := by
      intro i hi j hj hij
      have hdi := (mem_filter.mp hi).2
      have hdj := (mem_filter.mp hj).2
      dsimp [f] at hij
      omega
    have ht : T.image f ⊆ J m := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hjm := mem_range.mp (hS (mem_filter.mp hj).1)
      exact mem_range.mpr ((Nat.sub_le _ _).trans_lt hjm)
    have hc : (T.image f).card ≤ S.card := card_image_le.trans (card_filter_le _ _)
    obtain ⟨U,htU,hU,hcU⟩ := exists_subsuperset_card_eq ht hc (card_le_card hS)
    calc
      _ = ∑ i ∈ T.image f, A m F i := (sum_image hf).symm
      _ ≤ ∑ i ∈ U, A m F i := sum_le_sum_of_subset_of_nonneg htU (fun _ _ _ => ha _)
      _ ≤ _ := hmax U (mem_powersetCard.mpr ⟨hU,hcU⟩)
  have hex : (∑ j ∈ S, ∑ d ∈ J j, wt k d * A m F (j-d)) =
      ∑ d ∈ J m, wt k d * ∑ j ∈ S with d ≤ j, A m F (j-d) := by
    calc
      _ = ∑ j ∈ S, ∑ d ∈ J m, if d ≤ j then wt k d * A m F (j-d) else 0 := by
        refine sum_congr rfl fun j hj => ?_
        have hjm := mem_range.mp (hS hj)
        have he : ((J m).filter fun d => d ≤ j) = J j := by
          ext i
          simp only [mem_filter, J, mem_range]
          omega
        rw [← sum_filter, he]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun d _ => ?_
        rw [mul_sum, sum_filter]
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hconst : ((k:ℝ)+4)*8*((k:ℝ)+4) ≤ 1000*(k:ℝ)^2 := by
    nlinarith [sq_nonneg ((k:ℝ)-2)]
  calc
    _ ≤ ∑ j ∈ S, ((k:ℝ)+4) * 8 * ∑ d ∈ J j, wt k d * A m F (j-d) :=
      sum_le_sum fun j hj => wkBscale F y (p j) (hsplit j (hS hj)) (hpiece j (hS hj))
    _ = ((k:ℝ)+4)*8 * ∑ d ∈ J m, wt k d * ∑ j ∈ S with d ≤ j, A m F (j-d) := by
      rw [← mul_sum, hex]
    _ ≤ ((k:ℝ)+4)*8 * ∑ d ∈ J m, wt k d * ∑ i ∈ R, A m F i :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun d _ =>
        mul_le_mul_of_nonneg_left (hlag d) (wkBpos _ _).le) (by positivity)
    _ ≤ ((k:ℝ)+4)*8 * (((k:ℝ)+4) * ∑ i ∈ R, A m F i) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (wkBmass k m) har) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hconst har

end
end DyadicSelection

namespace DyadicSelection
open Finset
noncomputable section

private theorem pC_gap {k j x : ℕ} (hj : j ≤ k-1)
    (hd : (2:ℝ)^(j-1) ≤ |(x:ℝ) - ((2^(k-1) : ℕ) : ℝ)|) :
    (j:ℝ) ≤ peak k (2^(k-1)) - peak k x := by
  let c := 2^(k-1)
  have hc (i : ℕ) : tent c i c = 1 := by simp [tent]
  unfold peak
  rw [← sum_sub_distrib]
  calc
    (j:ℝ) = ∑ i ∈ range j, (tent c i c - tent c i x) := by
      have ht (i : ℕ) (hi : i ∈ range j) : tent c i x = 0 := by
        have h : i ≤ j-1 := by rw [mem_range] at hi; omega
        have h' : (2:ℝ)^i ≤ |(x:ℝ) - (c:ℝ)| :=
          le_trans (pow_le_pow_right₀ (by norm_num) h) hd
        exact max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity)).mpr h'))
      rw [sum_sub_distrib, sum_eq_zero ht]
      simp [hc]
    _ ≤ ∑ i ∈ range (k-1), (tent c i c - tent c i x) := by
      refine sum_le_sum_of_subset_of_nonneg (range_mono hj) ?_
      intro i _ _
      rw [hc]
      exact sub_nonneg.mpr (max_le zero_le_one (sub_le_self _ (by positivity)))

private theorem pC_sum {k : ℕ} (hk : 2 ≤ k) :
    (k:ℝ)^3 / 100 ≤ ∑ j ∈ range k, (j:ℝ)^2 / 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [sum_range_succ]
  | succ k hk ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h : (2:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith

private def pC_y (k j x : ℕ) : ℕ :=
  if 2^(k-1) < x ∧ x ≤ 2^(k-1)+2^j then 2^(k-1) else x

private theorem pC_B {k j : ℕ} (hk : 2 ≤ k) (hj : j < k) :
    (j:ℝ)^2 / 2 ≤ B k (peak k) (pC_y k) j := by
  unfold B
  obtain rfl | hj' := j.eq_zero_or_pos
  · norm_num
    exact sum_nonneg fun _ _ => sq_nonneg _
  let c := 2^(k-1)
  let S := Ioc (c+2^(j-1)) (c+2^j)
  have hpow (n : ℕ) (hn : 0 < n) : 2^n = 2^(n-1) * (2:ℕ) := by
    rw [←pow_succ, Nat.sub_add_cancel hn]
  have hsub : S ⊆ I k := by
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    have h : 2^j ≤ c := Nat.pow_le_pow_right (by decide) (by omega)
    apply mem_Icc.mpr
    refine ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hl),hu.trans ?_⟩
    rw [hpow k (by omega),Nat.mul_two]
    exact Nat.add_le_add_left h c
  have hcard : S.card = 2^(j-1) := by
    rw [show S = Ioc (c+2^(j-1)) (c+2^j) from rfl, Nat.card_Ioc, hpow j hj']
    omega
  refine (le_div_iff₀ (by positivity)).mpr ?_
  calc
    (j:ℝ)^2 / 2 * 2^j = ∑ _x ∈ S, (j:ℝ)^2 := by
      rw [sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have e : (2:ℝ)^j = 2^(j-1)*2 := by exact_mod_cast hpow j hj'
      rw [e]
      ring
    _ ≤ ∑ x ∈ S, (peak k x - peak k (pC_y k j x))^2 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
      have hy : pC_y k j x = c := ite_eq_left ⟨by change c < x; omega,hu⟩
      have hd : (2:ℝ)^(j-1) ≤ |(x:ℝ)-(c:ℝ)| := by
        apply le_trans _ (le_abs_self _)
        rw [le_sub_iff_add_le,add_comm]
        exact_mod_cast hl.le
      rw [hy, ← neg_sq (peak k x - peak k c), neg_sub]
      exact pow_le_pow_left₀ (by positivity) (pC_gap (k:=k) (by omega) hd) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _

theorem peakLower (k : ℕ) (hk : 2 ≤ k) :
    ∃ y : ℕ → ℕ → ℕ, ok k (2^k) y ∧
      0 < (∑ j ∈ J k, A k (peak k) j) ∧
      (k:ℝ)^3 / 100 ≤ ∑ j ∈ J k, B k (peak k) y j := by
  refine ⟨pC_y k, ?_, ?_, ?_⟩
  · intro j _
    constructor
    · intro x _
      unfold pC_y
      split
      · rename_i h
        exact ⟨Nat.sub_le_iff_le_add.mpr h.2,h.1.le⟩
      · exact ⟨Nat.sub_le _ _,le_rfl⟩
    · intro a
      apply le_trans (card_filter_le _ _)
      simp [I,Nat.card_Icc]
  · refine sum_pos' (fun _ _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)) ⟨k,mem_range.mpr (by omega),?_⟩
    let c := 2^(k-1)
    have hc : c ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have hc' : 0 < c := by unfold c; positivity
    refine div_pos (sum_pos' (fun _ _ => sq_nonneg _)
      ⟨c,mem_Icc.mpr ⟨hc',hc⟩,?_⟩) (by positivity)
    have hd : (2:ℝ)^(k-1-1) ≤ |((0:ℕ):ℝ) - (c:ℝ)| := by
      rw [Nat.cast_zero,zero_sub,abs_neg,abs_of_nonneg (by positivity)]
      unfold c
      exact_mod_cast Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : k-1-1 ≤ k-1)
    have h : 0 < peak k c - peak k 0 :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < k-1)) (pC_gap (k:=k) le_rfl hd)
    rw [Nat.sub_eq_zero_of_le hc]
    exact pow_pos h _
  · refine (pC_sum hk).trans ?_
    have hsub : range k ⊆ J k := range_mono (by omega)
    refine (sum_le_sum (s := range k) (fun j hj => pC_B hk (mem_range.mp hj))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

end
end DyadicSelection

namespace DyadicSelection
open Finset
noncomputable section

private theorem avgDiff (F : ℕ → ℝ) (j x : ℕ) :
    M F j (x+1) - M F j x = (F (x+1) - F (x+1 - 2^j))/(2:ℝ)^j := by
  unfold M
  rw [← sub_div]
  have hh := sum_range_sub' (fun t => F (x+1-t)) (2^j)
  simp only [Nat.sub_zero, Nat.add_sub_add_right, sum_sub_distrib] at hh
  rw [hh]

private theorem middleAt (F : ℕ → ℝ) (j x y : ℕ)
    (hxy : x - 2^j ≤ y) (hyx : y ≤ x) :
    (M F j x - M F j y)^2 ≤
      (∑ z ∈ Ico y x, (F (z+1) - F (z+1 - 2^j))^2)/(2:ℝ)^j := by
  rw [← sum_Ico_sub (M F j) hyx]
  simp only [avgDiff, ← sum_div, div_pow]
  have hp : (0:ℝ)<2^j := by positivity
  have h := sum_mul_sq_le_sq_mul_sq (Ico y x) (fun _ => (1:ℝ))
    (fun z => F (z+1) - F (z+1 - 2^j))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at h
  have hn : ((x-y:ℕ):ℝ) ≤ 2^j := by
    exact_mod_cast (show x-y ≤ 2^j by omega)
  rw [div_le_div_iff₀ (sq_pos_of_pos hp) hp]
  refine (mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right hn
    (sum_nonneg (fun _ _ => sq_nonneg _)))) hp.le).trans_eq ?_
  ring

theorem middle {m j : ℕ} (F : ℕ → ℝ) (z : ℕ → ℕ)
    (hnear : ∀ x ∈ I m, x - 2^j ≤ z x ∧ z x ≤ x) :
    (∑ x ∈ I m, (M F j x - M F j (z x))^2)/(2:ℝ)^j ≤ A m F j := by
  let f (a : ℕ) := (F (a+1) - F (a+1-2^j))^2
  let N := 2^m
  have hsplit (x : ℕ) (hx : x ∈ I m) :
      (∑ a ∈ Ico (z x) x, f a) =
        ∑ a ∈ range N, if z x ≤ a ∧ a < x then f a else 0 := by
    rw [← sum_filter]
    have hEq : Ico (z x) x = (range N).filter (fun a => z x ≤ a ∧ a < x) := by
      have h : x ≤ N := (mem_Icc.mp hx).2
      ext a
      simp only [mem_Ico, mem_filter, mem_range]
      omega
    rw [hEq]
  have hcount (a : ℕ) :
      (∑ x ∈ I m, if z x ≤ a ∧ a < x then f a else 0) ≤ (2:ℝ)^j * f a := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hs : (I m).filter (fun x => z x ≤ a ∧ a < x) ⊆ Ioc a (a+2^j) := by
      intro x hx
      obtain ⟨hx1,hx2,hx3⟩ := mem_filter.mp hx
      have := (hnear x hx1).1
      exact mem_Ioc.mpr ⟨hx3, by omega⟩
    have hc := card_le_card hs
    rw [Nat.card_Ioc, Nat.add_sub_cancel_left] at hc
    exact_mod_cast hc
  have heq : (∑ a ∈ range N, f a) = ∑ x ∈ I m, (F x - F (x-2^j))^2 := by
    refine sum_nbij' (fun a => a+1) (fun x => x-1) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (mem_range.mp ha)⟩
    · intro x hx
      obtain ⟨hx,h'⟩ := mem_Icc.mp hx
      rw [mem_range]
      unfold N
      omega
    · intro a _
      omega
    · intro x hx
      have := (mem_Icc.mp hx).1
      omega
    · intro a _
      rfl
  unfold A
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ x ∈ I m, (∑ a ∈ Ico (z x) x, f a)/(2:ℝ)^j :=
      sum_le_sum fun x hx => middleAt F j x (z x) (hnear x hx).1 (hnear x hx).2
    _ = (∑ a ∈ range N, ∑ x ∈ I m, if z x ≤ a ∧ a < x then f a else 0)/(2:ℝ)^j := by
      rw [← sum_div, sum_comm (s := range N)]
      exact congrArg (· / (2:ℝ)^j) (sum_congr rfl hsplit)
    _ ≤ (∑ a ∈ range N, (2:ℝ)^j * f a)/(2:ℝ)^j :=
      div_le_div_of_nonneg_right (sum_le_sum fun a _ => hcount a) (by positivity)
    _ = _ := by rw [← mul_sum, heq, mul_div_cancel_left₀ _ (by positivity)]

end
end DyadicSelection

namespace DyadicSelection
open Finset
noncomputable section

private theorem tentRange (c i x : ℕ) : 0 ≤ tent c i x ∧ tent c i x ≤ 1 := by
  unfold tent
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (sub_le_self _ (by positivity))

private theorem tentSupport {c i x : ℕ} (h : tent c i x ≠ 0) :
    c < x + 2^i ∧ x < c + 2^i := by
  have hx : 0 < 1 - |(x:ℝ)-c|/(2:ℝ)^i := by
    by_contra! hh
    exact h (max_eq_left hh)
  have hx' := abs_lt.mp ((div_lt_iff₀ (by positivity : (0:ℝ) < 2^i)).mp (sub_pos.mp hx))
  constructor
  · exact_mod_cast (show (c:ℝ) < (x:ℝ) + 2^i by linarith)
  · exact_mod_cast (show (x:ℝ) < (c:ℝ) + 2^i by linarith)

private theorem tentDist (c i j x : ℕ) :
    |tent c i x - tent c i (x-2^j)| ≤ min 1 ((2:ℝ)^j/2^i) := by
  refine le_min ?_ ?_
  · obtain ⟨h₀,h₁⟩ := tentRange c i x
    obtain ⟨h₂,h₃⟩ := tentRange c i (x-2^j)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · unfold tent
    rw [max_comm 0, max_comm (0:ℝ)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^i)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    have hx : (↑(x-2^j : ℕ) : ℝ) ≤ x := by exact_mod_cast Nat.sub_le x (2^j)
    rw [abs_of_nonpos (sub_nonpos.mpr hx), neg_sub, sub_le_iff_le_add]
    exact_mod_cast (show x ≤ 2^j + (x-2^j) by omega)

private theorem tentTotal (m c i j : ℕ) (hc : 2^i ≤ c) :
    (∑ x ∈ I m, (tent c i x - tent c i (x-2^j))^2) ≤
      4 * (2:ℝ)^i * (min 1 ((2:ℝ)^j/2^i))^2 := by
  let S := Ico (c-2^i) (c+2^i) ∪ Ico (c-2^i+2^j) (c+2^i+2^j)
  let D (x : ℕ) := (tent c i x - tent c i (x-2^j))^2
  have hcard : S.card ≤ 4*2^i := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Ico, Nat.card_Ico]
    omega
  have hs {x : ℕ} (hx : x ∉ S) : D x = 0 := by
    have hu : tent c i x = 0 := by
      by_contra he
      have := tentSupport he
      exact hx (mem_union.mpr (.inl (mem_Ico.mpr (by omega))))
    have hv : tent c i (x-2^j) = 0 := by
      by_contra he
      have := tentSupport he
      exact hx (mem_union.mpr (.inr (mem_Ico.mpr (by omega))))
    simp only [D, hu, hv, sub_self, zero_pow (by decide : 2 ≠ 0)]
  let b := min 1 ((2:ℝ)^j/2^i)
  calc
    _ = ∑ x ∈ (I m).filter (· ∈ S), D x := by
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by
        change D x = _
        split
        · rfl
        · exact hs ‹_›
    _ ≤ ∑ x ∈ S, D x := sum_le_sum_of_subset_of_nonneg
      (fun x hx => (mem_filter.mp hx).2) fun _ _ _ => sq_nonneg _
    _ ≤ S.card • (b^2) := sum_le_card_nsmul _ _ _ fun x _ =>
      (sq_le_sq.mpr ((tentDist c i j x).trans (le_abs_self b)))
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (S.card:ℝ) ≤ 4 * 2^i) (sq_nonneg _)

private theorem tentAll (k j : ℕ)
    (hw : (∑ i ∈ range (k-1), (3/4:ℝ)^(Nat.dist i j)) ≤ 8)
    (ht : ∀ i : ℕ, 4 * (2:ℝ)^i * (min 1 ((2:ℝ)^j/2^i))^2 ≤
        4 * ((3/4:ℝ)^(Nat.dist i j))^2 * 2^j) :
    A k (peak k) j ≤ 256 := by
  let w (i : ℕ) := (3/4:ℝ)^(Nat.dist i j)
  let c := 2^(k-1)
  let S := range (k-1)
  let D (i x : ℕ) := tent c i x - tent c i (x-2^j)
  let R (i x : ℕ) := (D i x)^2 / w i
  have hW : ∑ i ∈ S, w i ≤ 8 := hw
  have hpos (i : ℕ) : 0 < w i := by unfold w; positivity
  have row (x : ℕ) :
      (peak k x - peak k (x-2^j))^2 ≤ 8 * ∑ i ∈ S, R i x := by
    have hR : ∀ i ∈ S, 0 ≤ R i x := fun i _ => div_nonneg (sq_nonneg _) (hpos i).le
    have hh : peak k x - peak k (x-2^j) = ∑ i ∈ S, D i x := by
      unfold peak
      rw [← sum_sub_distrib]
    rw [hh]
    exact (sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun i _ => (hpos i).le)
      hR (fun i _ => le_of_eq (mul_div_cancel₀ ((D i x)^2) (hpos i).ne').symm)).trans
      (mul_le_mul_of_nonneg_right hW (sum_nonneg hR))
  have col (i : ℕ) (hi : i ∈ S) :
      (∑ x ∈ I k, R i x) ≤ w i * (4 * (2:ℝ)^j) := by
    have hc : 2^i ≤ c := Nat.pow_le_pow_right (by decide) (le_of_lt (mem_range.mp hi))
    simp only [R, ← sum_div]
    rw [div_le_iff₀ (hpos i)]
    refine ((tentTotal k c i j hc).trans (ht i)).trans_eq ?_
    unfold w
    ring
  unfold A
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ x ∈ I k, 8 * ∑ i ∈ S, R i x := sum_le_sum fun x _ => row x
    _ = 8 * ∑ i ∈ S, ∑ x ∈ I k, R i x := by rw [← mul_sum, sum_comm]
    _ ≤ 8 * ∑ i ∈ S, w i * (4 * (2:ℝ)^j) :=
      mul_le_mul_of_nonneg_left (sum_le_sum col) (by norm_num)
    _ ≤ 8 * (8 * (4 * (2:ℝ)^j)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (by positivity)) (by norm_num)
    _ = _ := by ring

end
end DyadicSelection

namespace DyadicSelection
open Finset

theorem dyadicUpper {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (F : ℕ → ℝ)
    (y : ℕ → ℕ → ℕ) (hy : ok m (2^k) y) (S : Finset ℕ) (hS : S ⊆ J m) :
    ∃ R : Finset ℕ, R ⊆ J m ∧ R.card = S.card ∧
      (∑ j ∈ S, B m F y j) ≤ 1000*(k:ℝ)^2*(∑ j ∈ R, A m F j) := by
  let d (i x : ℕ) := M F i x - M F (i+1) x
  let p (j i x : ℕ) :=
    if i = j then M F j x - M F j (y j x) else d i x - d i (y j x)
  have ht (j x : ℕ) : (∑ i ∈ range j, d i x) = F x - M F j x := by
    have h0 : M F 0 x = F x := by simp [M]
    exact (sum_range_sub' (fun i => M F i x) j).trans (by rw [h0])
  have hsplit (j : ℕ) (_ : j ∈ J m) (x : ℕ) (_ : x ∈ I m) :
      F x - F (y j x) = ∑ i ∈ J j, p j i x := by
    have he : (∑ i ∈ range j, p j i x) = ∑ i ∈ range j, (d i x - d i (y j x)) :=
      sum_congr rfl fun i hi => ite_eq_right (mem_range.mp hi).ne
    rw [J, sum_range_succ, he, sum_sub_distrib, ht, ht, show p j j x = _ from ite_eq_left rfl]
    ring
  have hc (a : ℕ) : ((I m).filter fun x => id x = a).card ≤ 2^k := by
    have hs : (I m).filter (fun x => id x = a) ⊆ ({a} : Finset ℕ) :=
      fun _ hx => mem_singleton.mpr (mem_filter.mp hx).2
    exact (card_le_card hs).trans (by simpa using (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := k)))
  refine majorization hk F y p hsplit ?_ S hS
  intro j hj i hi
  obtain ⟨hn, hm⟩ := hy j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) with rfl | hij
  · simp only [p, ite_true, wt, Nat.sub_self, Nat.zero_sub, pow_zero, one_pow, mul_one]
    refine (middle F (y i) hn).trans ?_
    exact le_mul_of_one_le_left
      (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (by norm_num)
  · have hx := avgStep F id (m := m) (k := k) (fun _ _ => ⟨Nat.sub_le _ _, le_rfl⟩) hc hij
    have hz := avgStep F (y j) hn hm hij
    change (∑ x ∈ I m, (d i x)^2) / (2:ℝ)^j ≤ 2 * wt k (j-i)^2 * A m F i at hx
    change (∑ x ∈ I m, (d i (y j x))^2) / (2:ℝ)^j ≤ 2 * wt k (j-i)^2 * A m F i at hz
    calc
      _ ≤ (∑ x ∈ I m, (2 * (d i x)^2 + 2 * (d i (y j x))^2)) / (2:ℝ)^j := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        refine sum_le_sum fun x _ => ?_
        dsimp only [p]
        rw [ite_eq_right hij.ne]
        nlinarith only [sq_nonneg (d i x + d i (y j x))]
      _ = 2 * ((∑ x ∈ I m, (d i x)^2) / (2:ℝ)^j) +
          2 * ((∑ x ∈ I m, (d i (y j x))^2) / (2:ℝ)^j) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_div, mul_div_assoc, mul_div_assoc]
      _ ≤ _ := by linarith only [hx,hz]

end DyadicSelection

namespace DyadicSelection
open Finset
noncomputable section

theorem tentWeight (n j : ℕ) : (∑ i ∈ range n, (3/4:ℝ)^(Nat.dist i j)) ≤ 8 := by
  let u (i : ℕ) := if i ≤ j then 7 - 3 * (3/4:ℝ)^(j-i) else 4 * (3/4:ℝ)^(i-j)
  have hdiff (i : ℕ) : (3/4:ℝ)^(Nat.dist i j) = u i - u (i+1) := by
    dsimp only [u]
    rcases lt_trichotomy i j with h|rfl|h
    · rw [ite_eq_left h.le, ite_eq_left (show i+1 ≤ j from h), Nat.dist_eq_sub_of_le h.le,
        show j-i = j-(i+1)+1 by omega, pow_succ]
      ring
    · rw [ite_eq_left (le_refl _), ite_eq_right (by omega : ¬ i+1 ≤ i), Nat.dist_self,
        Nat.sub_self, Nat.add_sub_cancel_left]
      norm_num
    · rw [ite_eq_right h.not_ge, ite_eq_right (show ¬ i+1 ≤ j by omega),
        Nat.dist_eq_sub_of_le_right h.le, show i+1-j = i-j+1 by omega, pow_succ]
      ring
  have hu : 0 ≤ u n := by
    dsimp only [u]
    split
    · linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (n := j-n)]
    · positivity
  have hu0 : u 0 ≤ 8 := by
    dsimp only [u]
    rw [ite_eq_left (Nat.zero_le _)]
    exact (sub_le_self _ (by positivity)).trans (by norm_num)
  calc
    _ = ∑ i ∈ range n, (u i - u (i+1)) := sum_congr rfl fun i _ => hdiff i
    _ = u 0 - u n := sum_range_sub' u n
    _ ≤ 8 := (sub_le_self _ hu).trans hu0

private theorem wkGscale {i j : ℕ} (h : i ≤ j) :
    (2:ℝ)^i ≤ ((3/4:ℝ)^(Nat.dist i j))^2 * 2^j := by
  have hu := one_le_pow₀ (by norm_num : (1:ℝ) ≤ (3/4)^2 * 2) (n := j-i)
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul] at hu
  rw [Nat.dist_eq_sub_of_le h, show (2:ℝ)^j = 2^(j-i) * 2^i by
    rw [← pow_add, Nat.sub_add_cancel h], ← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hu

theorem tentRatio (i j : ℕ) :
    4 * (2:ℝ)^i * (min 1 ((2:ℝ)^j/2^i))^2 ≤
      4 * ((3/4:ℝ)^(Nat.dist i j))^2 * 2^j := by
  rcases le_total i j with h|h
  · have hp : (1:ℝ) ≤ 2^j / 2^i :=
      (one_le_div (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)
    rw [min_eq_left hp, one_pow, mul_one, mul_assoc]
    exact mul_le_mul_of_nonneg_left (wkGscale h) (by norm_num)
  · have hp : (2:ℝ)^j / 2^i ≤ 1 :=
      (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) h)
    rw [min_eq_right hp, Nat.dist_comm]
    calc
      _ = 4 * ((2:ℝ)^j / 2^i) * 2^j := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (by positivity)).mpr (wkGscale h)) (by norm_num)) (by positivity)

end
end DyadicSelection

open DyadicSelection in
theorem Conjectures.TriangleLogSaving.Wk01 : (open scoped Classical in
let I := fun m : ℕ => Finset.Icc 1 (2^m)
let J := fun m : ℕ => Finset.range (m+1)
let ok := fun (m K : ℕ) (y : ℕ → ℕ → ℕ) =>
 ∀ j ∈ J m, (∀ x ∈ I m, x - 2^j ≤ y j x ∧ y j x ≤ x) ∧
 (∀ a : ℕ, ((I m).filter fun x => y j x = a).card ≤ K)
let A := fun (m : ℕ) (F : ℕ → ℝ) (j : ℕ) =>
 (∑ x ∈ I m, (F x - F (x - 2^j))^2) / (2:ℝ)^j
let B := fun (m : ℕ) (F : ℕ → ℝ) (y : ℕ → ℕ → ℕ) (j : ℕ) =>
 (∑ x ∈ I m, (F x - F (y j x))^2) / (2:ℝ)^j
∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ k : ℕ, 2 ≤ k →
 (∀ (m : ℕ) (F : ℕ → ℝ) (y : ℕ → ℕ → ℕ), ok m (2^k) y →
  ∀ S : Finset ℕ, S ⊆ J m → ∃ R : Finset ℕ, R ⊆ J m ∧ R.card = S.card ∧
  (∑ j ∈ S, B m F y j) ≤ C*(k:ℝ)^2*(∑ j ∈ R, A m F j)) ∧
 (∃ (m : ℕ) (F : ℕ → ℝ) (y : ℕ → ℕ → ℕ), ok m (2^k) y ∧
   0 < (∑ j ∈ J m, A m F j) ∧
   c*(k:ℝ)^2*(∑ j ∈ J m, A m F j) ≤ ∑ j ∈ J m, B m F y j)) := by
  intro _I _J _ok _A _B
  refine ⟨1/51200, 1000, by norm_num, by norm_num, ?_⟩
  intro k hk
  refine ⟨dyadicUpper hk, ?_⟩
  obtain ⟨y,hy,hpos,hl⟩ := peakLower k hk
  refine ⟨k, peak k, y, hy, hpos, le_trans ?_ hl⟩
  have hcard : (J k).card = k+1 := Finset.card_range _
  have hsum : (∑ j ∈ J k, A k (peak k) j) ≤ (k:ℝ) * 512 := by
    have hb := Finset.sum_le_card_nsmul (J k) (A k (peak k)) 256
      (fun j _ => tentAll k j (tentWeight (k-1) j) (fun i => tentRatio i j))
    rw [hcard, nsmul_eq_mul] at hb
    push_cast at hb
    have h : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1:ℝ)/51200*k^2)).trans_eq
    (by ring)
