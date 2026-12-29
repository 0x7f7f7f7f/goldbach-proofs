import Conjectures.TriangleLogSaving.Hd01.Repairs
import Mathlib.Data.Finset.Max

-- ResGrowth
section
open Finset Filter

noncomputable section
namespace HD01.Res

open scoped Classical

variable {α : Type} {T : Finset α} {l : Labels α} {R : ℕ → Links} {q s K : ℕ}

def ball (l : Labels α) (R : ℕ → Links) (T : Finset α) (n : ℕ) (i : Side) (e : α) :=
  T.filter fun f => R n i (l i e) (l i f)

theorem Rules.self_mem (r : Rules l T q R) (n : ℕ) (i : Side) {e : α} (he : e ∈ T) :
    e ∈ ball l R T n i e := mem_filter.mpr ⟨he, r.refl n i _⟩

def Good (l : Labels α) (R : ℕ → Links) (T : Finset α) (K n : ℕ) (e : α) : Prop :=
  ∀ i, (ball l R T (n+4) i e).card ≤ K * (ball l R T n i e).card

private theorem frequency (f : ℕ → ℕ) (hf : Monotone f) (h0 : 1 ≤ f 0)
    (hs : f s ≤ (2^s)^2001) (hk : K = 2^(8 * 2001)) :
    8 * (∑ t ∈ range s, if K * f t < f (t+1) then 1 else 0) ≤ s := by
  let n (u : ℕ) := ∑ t ∈ range u, if K * f t < f (t+1) then 1 else 0
  have h (u : ℕ) : K^(n u) ≤ f u := by
    induction u with
    | zero => simpa only [n, range_zero, sum_empty, pow_zero] using h0
    | succ t ih =>
      rw [show n (t+1) = n t + (if K * f t < f (t+1) then 1 else 0)
        by simp only [n, sum_range_succ]]
      split
      next ht =>
        rw [pow_succ, mul_comm]
        exact (Nat.mul_le_mul_left K ih).trans ht.le
      next => exact ih.trans (hf (Nat.le_succ _))
  have hh := (h s).trans hs
  rw [hk, ← pow_mul, ← pow_mul, Nat.pow_le_pow_iff_right (by decide)] at hh
  change 8 * n s ≤ s
  omega

private theorem few_bad (r : Rules l T (4*s) R) (ht : T.card ≤ (2^s)^2001)
    (hk : K = 2^(8 * 2001)) (e : α) (he : e ∈ T) :
    8 * (∑ t ∈ range s, if ¬ Good l R T K (4*t) e then 1 else 0) ≤ 4*s := by
  let f (i : Side) (t : ℕ) := (ball l R T (4*t) i e).card
  let g (i : Side) (t : ℕ) := if K * f i t < f i (t+1) then 1 else 0
  have hg (i : Side) : 8 * (∑ t ∈ range s, g i t) ≤ s := by
    refine frequency (f i) ?_ (card_pos.mpr ⟨e, r.self_mem _ i he⟩)
      ((card_filter_le _ _).trans ht) hk
    intro a b hab
    refine card_le_card fun z hz => ?_
    obtain ⟨hz', hz''⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz', r.mono (Nat.mul_le_mul_left _ hab) hz''⟩
  have h (t : ℕ) : (if ¬ Good l R T K (4*t) e then 1 else 0) ≤ ∑ i, g i t := by
    split
    next ht =>
      obtain ⟨i, hi⟩ := not_forall.mp ht
      refine le_trans ?_ (single_le_sum (f := fun j => g j t)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
      have hlt : K * f i t < f i (t+1) := by
        rw [show f i (t+1) = (ball l R T (4*t+4) i e).card by simp only [f, Nat.mul_succ]]
        exact lt_of_not_ge hi
      simp only [g, hlt, ↓reduceIte, le_refl]
    next => exact Nat.zero_le _
  refine (Nat.mul_le_mul_left _ (sum_le_sum (fun t _ => h t))).trans ?_
  rw [sum_comm, mul_sum]
  exact (sum_le_card_nsmul _ _ s (fun i _ => hg i)).trans (by simp [Side])

theorem growth (r : Rules l T (4*s) R) (hs : 0 < s) (ht : T.card ≤ (2^s)^2001)
    (hk : K = 2^(8 * 2001)) :
    ∃ n : ℕ, n+4 ≤ 4*s ∧ T.card ≤ 2 * (T.filter (Good l R T K n)).card := by
  let bad (t : ℕ) := T.filter fun e => ¬ Good l R T K (4*t) e
  have hm : (∑ t ∈ range s, 8 * (bad t).card) ≤ T.card * (4*s) := by
    simp only [bad, card_filter, mul_sum]
    rw [sum_comm]
    apply sum_le_card_nsmul
    intro e he
    rw [← mul_sum]
    exact few_bad r ht hk e he
  by_contra! h
  have hlt : (∑ _t ∈ range s, 4 * T.card) < ∑ t ∈ range s, 8 * (bad t).card := by
    refine sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hs.ne') fun t ht' => ?_
    have := h (4*t) (by have := mem_range.mp ht'; omega)
    have hc := card_filter_add_card_filter_not (s := T) (Good l R T K (4*t))
    dsimp only [bad]
    omega
  refine (hlt.trans_le hm).not_ge ?_
  rw [sum_const, smul_eq_mul, card_range]
  exact le_of_eq (by ring)

end HD01.Res
end
end

-- ResGreedy
section
open Finset Filter

noncomputable section
namespace HD01.Res

open scoped Classical

variable {α : Type} {T W : Finset α} {l : Labels α} {R : ℕ → Links} {q K n : ℕ}

def rate (l : Labels α) (R : ℕ → Links) (T W : Finset α) (n : ℕ) (i : Side) (e : α) : ℝ :=
  (ball l R W n i e).card / ((ball l R T (n+3) i e).card : ℝ)

private theorem charge (r : Rules l T q R) (h : W ⊆ T)
    (hg : ∀ e ∈ W, Good l R T K n e) (i : Side) (e : α) (he : e ∈ W) :
    (1 : ℝ) ≤ K * ∑ z ∈ ball l R T n i e, ((ball l R T (n+3) i z).card : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < (ball l R T n i e).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨e, r.self_mem _ _ (h he)⟩)
  have hi (z : α) (hz : z ∈ ball l R T n i e) :
      ((ball l R T n i e).card : ℝ)⁻¹ ≤
        (K : ℝ) * ((ball l R T (n+3) i z).card : ℝ)⁻¹ := by
    obtain ⟨hz', hez⟩ := mem_filter.mp hz
    have hz0 : (0 : ℝ) < (ball l R T (n+3) i z).card :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨z, r.self_mem _ _ hz'⟩)
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hp hz0, one_mul]
    have hs : ball l R T (n+3) i z ⊆ ball l R T (n+4) i e := by
      intro f hf
      obtain ⟨hf', hzf⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨hf', r.triple (r.mono (Nat.le_add_right n 3) hez)
        hzf (r.refl _ _ _)⟩
    exact_mod_cast (card_le_card hs).trans (hg e he i)
  rw [mul_sum]
  simpa only [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hp.ne'] using sum_le_sum hi

/-- Double count the rate with which a candidate centre captures good samples. -/
theorem lower_rate (r : Rules l T q R) (h : W ⊆ T)
    (hg : ∀ e ∈ W, Good l R T K n e) (i : Side) :
    (W.card : ℝ) ≤ K * ∑ z ∈ T, rate l R T W n i z := by
  have hsum := sum_le_sum (charge r h hg i)
  simp only [sum_const, nsmul_eq_mul, mul_one, ← mul_sum, ball, sum_filter] at hsum
  rw [sum_comm] at hsum
  refine hsum.trans_eq (congrArg (fun y : ℝ => (K : ℝ) * y) (sum_congr rfl ?_))
  intro z _
  unfold rate
  have hi (e : α) : R n i (l i e) (l i z) ↔ R n i (l i z) (l i e) := ⟨r.symm, r.symm⟩
  simp_rw [hi]
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rfl

def Separate (l : Labels α) (R : ℕ → Links) (A : Finset α) (n : ℕ) (i : Side) : Prop :=
  ∀ e ∈ A, ∀ f ∈ A, R (n+3) i (l i e) (l i f) → e = f

private theorem greedy_step (r : Rules l T q R) (W : Finset α) (n : ℕ) (i : Side)
    (C : Finset α) (hc : C ⊆ T) :
    ∃ A : Finset α, A ⊆ C ∧ Separate l R A n i ∧
      (∑ z ∈ C, rate l R T W n i z) ≤ ∑ z ∈ A, ((ball l R W n i z).card : ℝ) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with h0 | h0
    · exact ⟨∅, empty_subset _, by simp [Separate], by simp [h0]⟩
    let u := rate l R T W n i
    obtain ⟨z, hz, hm⟩ := exists_max_image C u h0
    let B := ball l R T (n+3) i z
    let D := C ∩ B
    have hd : D ⊆ C := inter_subset_left
    have hzb : z ∈ B := r.self_mem _ _ (hc hz)
    have hzd : z ∈ D := mem_inter.mpr ⟨hz, hzb⟩
    have hs : (∑ y ∈ D, u y) ≤ ((ball l R W n i z).card : ℝ) := by
      have hb : (0 : ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr ⟨z, hzb⟩)
      have hu : 0 ≤ u z := by unfold u rate; positivity
      calc
        _ ≤ D.card • u z := sum_le_card_nsmul _ _ _ fun y hy => hm y (hd hy)
        _ = (D.card : ℝ) * u z := nsmul_eq_mul _ _
        _ ≤ (B.card : ℝ) * u z := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_le_card inter_subset_right)) hu
        _ = _ := mul_div_cancel₀ _ hb.ne'
    obtain ⟨A, ha, hsep, hsum⟩ := ih (C \ D) (sdiff_ssubset hd ⟨z, hzd⟩)
      (sdiff_subset.trans hc)
    have hza : z ∉ A := fun hz' => (mem_sdiff.mp (ha hz')).2 hzd
    have hfar (e : α) (he : e ∈ A) : ¬ R (n+3) i (l i z) (l i e) := by
      obtain ⟨he', hnd⟩ := mem_sdiff.mp (ha he)
      exact fun h => hnd (mem_inter.mpr ⟨he', mem_filter.mpr ⟨hc he', h⟩⟩)
    refine ⟨insert z A, insert_subset hz (ha.trans sdiff_subset), ?_, ?_⟩
    · intro a ha' b hb' hab
      rcases mem_insert.mp ha' with rfl | ha2 <;> rcases mem_insert.mp hb' with rfl | hb2
      · rfl
      · exact (hfar b hb2 hab).elim
      · exact (hfar a ha2 (r.symm hab)).elim
      · exact hsep _ ha2 _ hb2 hab
    · rw [sum_insert hza, ← sum_sdiff hd, add_comm]
      exact add_le_add hs hsum

theorem same_center (r : Rules l T q R) {A : Finset α} {i : Side}
    (h : Separate l R A n i) {e f : α} (he : e ∈ A) (hf : f ∈ A) {a : Tag}
    (he' : R n i (l i e) a) (hf' : R n i (l i f) a) : e = f :=
  h _ he _ hf (r.mono (show n+1 ≤ n+3 by omega)
    (r.triple he' (r.symm hf') (r.refl _ _ _)))

theorem block (r : Rules l T q R) (h : W ⊆ T) (hg : ∀ e ∈ W, Good l R T K n e) (i : Side) :
    ∃ V : Finset α, ∃ b : Tag → Tag, V ⊆ W ∧ (W.card : ℝ) ≤ K * (V.card : ℝ) ∧
      (∀ e ∈ V, R n i (l i e) (b (l i e))) ∧
      ∀ e ∈ V, ∀ f ∈ V, R (n+3) i (b (l i e)) (b (l i f)) → b (l i e) = b (l i f) := by
  obtain ⟨A, _, hsep, hsum⟩ := greedy_step r W n i T (Subset.refl _)
  let L := ball l R W n i
  have hd : (A : Set α).PairwiseDisjoint L := by
    intro e he f hf hne
    exact disjoint_left.mpr fun z hze hzf =>
      hne (same_center r hsep he hf (mem_filter.mp hze).2 (mem_filter.mp hzf).2)
  have pick (a : Tag) : ∃ t : Tag, ∀ z ∈ A, R n i (l i z) a → t = l i z := by
    by_cases ha : ∃ z ∈ A, R n i (l i z) a
    · obtain ⟨z, hz, hz'⟩ := ha
      exact ⟨l i z, fun y hy hy' => congrArg (l i) (same_center r hsep hz hy hz' hy')⟩
    · exact ⟨a, fun z hz hz' => (ha ⟨z, hz, hz'⟩).elim⟩
  choose b hb using pick
  refine ⟨A.biUnion L, b, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨_, _, he'⟩ := mem_biUnion.mp he
    exact (mem_filter.mp he').1
  · rw [card_biUnion hd, Nat.cast_sum]
    exact (lower_rate r h hg i).trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  · intro e he
    obtain ⟨z, hz, he'⟩ := mem_biUnion.mp he
    have hez := (mem_filter.mp he').2
    rw [hb _ _ hz hez]
    exact r.symm hez
  · intro e he f hf hef
    obtain ⟨z, hz, he'⟩ := mem_biUnion.mp he
    obtain ⟨y, hy, hf'⟩ := mem_biUnion.mp hf
    rw [hb _ _ hz (mem_filter.mp he').2, hb _ _ hy (mem_filter.mp hf').2] at hef ⊢
    exact congrArg (l i) (hsep z hz y hy hef)

end HD01.Res
end
end

-- ResRepair
section
open Finset Filter

noncomputable section
namespace HD01.Res

def Repairs {α : Type} [DecidableEq α] (S T : Finset α)
    (l : Fin 4 → α → Tag) (b : Fin 4 → Tag → Tag) (D : ℕ) : Prop :=
  ∀ x : α → ℤ,
    (∀ e ∈ T, |x e| ≤ 1) →
    (∀ k : Fin 4 → Tag, (∑ e ∈ T, if (fun i => b i (l i e)) = k then x e else 0) = 0) →
    (∀ i a, |∑ e ∈ T, if l i e = a then x e else 0| ≤ 16) →
    ∃ y : α → ℤ, (∀ e ∈ T, y e = x e) ∧ (∀ e ∈ S, |y e| ≤ 1) ∧
      (∀ i a, (∑ e ∈ S, if l i e = a then y e else 0) = 0) ∧
      ((S \ T).filter (fun e => y e ≠ 0)).card ≤ D

variable {α : Type}

theorem regroup {β : Type} [DecidableEq β] (T : Finset α)
    (k : α → β) (x : α → ℤ) (f : β → Vec) :
    (∑ a ∈ T.image k, (∑ e ∈ T, if k e = a then x e else 0) • f a) =
    ∑ e ∈ T, x e • f (k e) := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := T) (t := T.image k)
    (g := k) (fun e he => mem_image_of_mem k he) (fun e => x e • f (k e)))
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, Finset.sum_smul]
  exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]

theorem demand (T : Finset α) (l : Labels α) (b : Side → Tag → Tag) (x : α → ℤ)
    (h : ∀ k : Side → Tag, (∑ e ∈ T, if (fun i => b i (l i e)) = k then x e else 0) = 0) :
    (∑ i, ∑ a ∈ T.image (l i), (score l T x i a) • shift i a (b i a)) = score l T x := by
  let k : α → Side → Tag := fun e i => b i (l i e)
  have hz (i : Side) : (∑ e ∈ T, x e • ray i (b i (l i e))) = 0 := by
    rw [← regroup T k x (fun z => ray i (z i))]
    exact sum_eq_zero fun a _ => by rw [show (∑ e ∈ T, if k e = a then x e else 0) = 0
      from h a, zero_smul]
  have ht (i : Side) :
      (∑ a ∈ T.image (l i), (score l T x i a) • shift i a (b i a)) =
      ∑ e ∈ T, x e • ray i (l i e) := by
    simp_rw [score_apply]
    rw [regroup T (l i) x (fun a => shift i a (b i a))]
    simp only [shift, smul_sub, sum_sub_distrib, hz i, sub_zero]
  simp_rw [ht]
  rw [sum_comm]
  simp only [score, leaf, Finset.smul_sum]

variable [DecidableEq α] {S T : Finset α} {l : Labels α} {D c m : ℕ}

theorem repair (hst : T ⊆ S) (hsize : ∀ i, (S.image (l i)).card ≤ m)
    (b : Side → Tag → Tag)
    (h : ∀ e ∈ T, ∀ i, Can l (S \ T) D c (shift i (l i e) (b i (l i e))))
    (hcost : 4 * (m * (16 * c)) ≤ D) : Repairs S T l b D := by
  intro x hx hcell hbound
  have hi (i : Side) : Can l (S \ T) D (m * (16 * c))
      (∑ a ∈ T.image (l i), (score l T x i a) • shift i a (b i a)) := by
    have hn := (card_le_card (image_mono (f := l i) hst)).trans (hsize i)
    refine (Can.sum ?_).mono (Subset.refl _) (Nat.mul_le_mul_right _ hn)
    intro a ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    exact (h e he i).int _ (by rw [score_apply]; exact hbound _ _)
  have hc := (Can.sum (s := univ) (fun i _ => hi i)).neg
  rw [demand T l b x hcell, show (univ : Finset Side).card = 4 by simp [Side]] at hc
  obtain ⟨P, hp, hn, z, hz, heq⟩ := hc ∅ (by simpa using hcost)
  have hp' : P ⊆ S \ T := hp.trans sdiff_subset
  have hd : Disjoint T P := disjoint_right.mpr fun e he => (mem_sdiff.mp (hp' he)).2
  have hsub : T ∪ P ⊆ S := union_subset hst (hp'.trans sdiff_subset)
  let y (e : α) := if e ∈ T ∪ P then if e ∈ T then x e else z e else 0
  refine ⟨y, fun e he => by simp [y, he], ?_, ?_, ?_⟩
  · intro e _
    by_cases het : e ∈ T
    · simpa [y, het] using hx e het
    by_cases hep : e ∈ P
    · simpa [y, het, hep] using hz e hep
    simp [y, het, hep]
  · have hy : score l S y = 0 := by
      unfold score
      rw [← sum_subset hsub (fun e _ he => by simp only [y, he, ↓reduceIte, zero_smul])]
      refine (sum_congr rfl (g := fun e => (if e ∈ T then x e else z e) • leaf l e)
        (fun e he => by simp only [y, he, ↓reduceIte])).trans ?_
      rw [← score, merge l T P x z hd, heq, add_neg_cancel]
    intro i a
    rw [← score_apply, hy]
    rfl
  · refine (card_le_card ?_).trans (hn.trans hcost)
    intro e he
    have he' := mem_filter.mp he
    by_contra hp0
    exact he'.2 (by simp [y, hp0, (mem_sdiff.mp he'.1).2])

end HD01.Res
end
end

-- ResSelect
section
open Finset Filter

noncomputable section
namespace HD01.Res

open scoped Classical

variable {α : Type} {T W : Finset α} {l : Labels α} {R : ℕ → Links} {q K n : ℕ}

theorem all_blocks (r : Rules l T q R) (h : W ⊆ T) (hg : ∀ e ∈ W, Good l R T K n e)
    (I : Finset Side) :
    ∃ V : Finset α, ∃ b : Side → Tag → Tag, V ⊆ W ∧
      (W.card : ℝ) ≤ (K : ℝ)^I.card * V.card ∧
      (∀ i ∈ I, ∀ e ∈ V, R n i (l i e) (b i (l i e))) ∧
      ∀ i ∈ I, ∀ e ∈ V, ∀ f ∈ V, R (n+3) i (b i (l i e)) (b i (l i f)) →
        b i (l i e) = b i (l i f) := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨W, fun _ a => a, Subset.refl _, by simp, by simp, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨U, a, hu, huc, hua, hus⟩ := ih
    obtain ⟨V, c, hv, hvc, hvc', hvs⟩ := block r (hu.trans h) (fun e he => hg e (hu he)) i
    refine ⟨V, fun j => if j = i then c else a j, hv.trans hu, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hi, pow_succ, mul_assoc]
      exact huc.trans (mul_le_mul_of_nonneg_left hvc (by positivity))
    · intro j hj e he
      rcases mem_insert.mp hj with rfl | hj
      · simpa only [↓reduceIte] using hvc' e he
      have hji : j ≠ i := fun hji => hi (hji ▸ hj)
      simpa only [hji, ↓reduceIte] using hua j hj e (hv he)
    · intro j hj e he f hf
      rcases mem_insert.mp hj with rfl | hj
      · simpa only [↓reduceIte] using hvs e he f hf
      have hji : j ≠ i := fun hji => hi (hji ▸ hj)
      simpa only [hji, ↓reduceIte] using hus j hj e (hv he) f (hv hf)

theorem select_blocks (r : Rules l T q R) (h : W ⊆ T) (hg : ∀ e ∈ W, Good l R T K n e)
    (hn : n+4 ≤ q) :
    ∃ V : Finset α, ∃ b : Side → Tag → Tag, V ⊆ T ∧
      (W.card : ℝ) ≤ (K : ℝ)^4 * V.card ∧
      (∀ e ∈ V, ∀ i, R n i (l i e) (b i (l i e))) ∧
      ∀ e ∈ V, ∀ f ∈ V, ∀ i, (∀ j, j ≠ i → b j (l j e) = b j (l j f)) →
        b i (l i e) = b i (l i f) := by
  obtain ⟨V, b, hv, hvc, hnear, hsep⟩ := all_blocks r h hg univ
  rw [show (univ : Finset Side).card = 4 by simp [Side]] at hvc
  have ht := hv.trans h
  refine ⟨V, b, ht, hvc, fun e he i => hnear i (mem_univ _) e he, ?_⟩
  intro e he f hf i heq
  have he' (j : Side) := hnear j (mem_univ _) e he
  have hf' (j : Side) := hnear j (mem_univ _) f hf
  have hlink : R (n+2) i (l i e) (l i f) := by
    refine r.close (n := n+1) (by omega) e (ht he) f (ht hf) i ?_
    intro j hj
    have hc := he' j
    rw [heq j hj] at hc
    exact r.triple hc (r.symm (hf' j)) (r.refl _ _ _)
  have hle : n ≤ n+2 := Nat.le_add_right n _
  exact hsep i (mem_univ _) e he f hf
    (r.triple (r.mono hle (r.symm (he' i))) hlink (r.mono hle (hf' i)))

theorem select [DecidableEq α] {S : Finset α} {s m D : ℕ}
    (hs : 0 < s) (hsize : ∀ i, (S.image (l i)).card ≤ m)
    (htop : S.card ≤ (2^s)^2001)
    (hk : K = 2^(8 * 2001))
    (hcost : 4 * (m * (16 * 6^(4*s))) ≤ D)
    (hpool : 2 * (4*s * (D * (4 * (m * (m * 2))))) ≤ S.card) :
    ∃ V : Finset α, ∃ b : Side → Tag → Tag, V ⊆ S ∧
      (S.card : ℝ) ≤ (4 * (K : ℝ)^4) * V.card ∧
      (∀ e ∈ V, ∀ f ∈ V, ∀ i, (∀ j, j ≠ i → b j (l j e) = b j (l j f)) →
        b i (l i e) = b i (l i f)) ∧ Repairs S V l b D := by
  obtain ⟨P, hp, hpc, R, r, hcan⟩ := layers (4*s) D hsize
  obtain ⟨n, hn, hgood⟩ := growth r hs ((card_le_card hp).trans htop) hk
  let W := P.filter (Good l R P K n)
  have hw : W ⊆ P := filter_subset _ _
  obtain ⟨V, b, hv, hvc, hnear, hsep⟩ := select_blocks r hw (fun e he => (mem_filter.mp he).2) hn
  refine ⟨V, b, hv.trans hp, ?_, hsep, ?_⟩
  · have hc : (S.card : ℝ) ≤ 4 * (W.card : ℝ) := by
      change P.card ≤ 2 * W.card at hgood
      exact_mod_cast (show S.card ≤ 4 * W.card by omega)
    rw [mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left hvc (by norm_num))
  · refine repair (hv.trans hp) hsize b ?_ hcost
    intro e he i
    have hle : n ≤ 4*s := by omega
    exact (hcan n hle i _ _ (hnear e he i)).mono
      (sdiff_subset_sdiff (Subset.refl _) hv) (Nat.pow_le_pow_right (by decide) hle)

end HD01.Res
end
end

-- ResMain
section
open Finset Filter

noncomputable section
namespace HD01.Res

private theorem budgets {Y s : ℕ} (hy : Y = 2^s) (hs : 6 ≤ s) :
    4 * (Y^626 * (16 * 6^(4*s))) ≤ Y^640 ∧
      2 * (4*s * (Y^640 * (4 * (Y^626 * (Y^626 * 2))))) ≤ Y^1950 := by
  have h64 : 64 ≤ Y := by
    rw [hy]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have hy0 : 0 < Y := by omega
  have hsy : s ≤ Y := hy ▸ (Nat.lt_two_pow_self (n := s)).le
  have h6 : 6^(4*s) ≤ Y^11 := by
    rw [hy, ← pow_mul, Nat.mul_comm s 11, pow_mul, pow_mul (2 : ℕ) 11 s]
    exact Nat.pow_le_pow_left (by decide) s
  have hmono {u v : ℕ} (h : u ≤ v) : Y^u ≤ Y^v := Nat.pow_le_pow_right hy0 h
  constructor
  · calc
      _ = 64 * (Y^626 * 6^(4*s)) := by ring
      _ ≤ Y * (Y^626 * Y^11) := Nat.mul_le_mul h64 (Nat.mul_le_mul_left _ h6)
      _ = Y^638 := by ring
      _ ≤ _ := hmono (show 638 ≤ 640 by decide)
  · calc
      _ = (64*s) * Y^1892 := by ring
      _ ≤ (Y*Y) * Y^1892 := Nat.mul_le_mul_right _ (Nat.mul_le_mul h64 hsy)
      _ = Y^1894 := by ring
      _ ≤ _ := hmono (show 1894 ≤ 1950 by decide)

theorem reserve : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ s : ℕ in atTop,
    let Y : ℕ := 2^s
    ∀ {α : Type} [DecidableEq α] (S : Finset α) (l : Fin 4 → α → Tag),
      Y^1950 ≤ S.card → S.card ≤ Y^2001 → (∀ i, (S.image (l i)).card ≤ Y^626) →
      ∃ T : Finset α, ∃ b : Fin 4 → Tag → Tag, T ⊆ S ∧ ρ * S.card ≤ (T.card : ℝ) ∧
        (∀ e ∈ T, ∀ f ∈ T, ∀ i : Fin 4,
          (∀ j, j ≠ i → b j (l j e) = b j (l j f)) → b i (l i e) = b i (l i f)) ∧
        Repairs S T l b (Y^640) := by
  let K : ℕ := 2^(8 * 2001)
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr (pow_pos (by decide) _)
  refine ⟨1 / (4 * (K : ℝ)^4), by positivity, eventually_atTop.mpr ⟨6, ?_⟩⟩
  intro s hs
  dsimp only
  intro α _ S l hmin hmax hsize
  have h := budgets (Y := 2^s) rfl hs
  obtain ⟨T, b, ht, hc, hb, hr⟩ := select (s := s) (K := K) (by omega)
    hsize hmax rfl h.1 (h.2.trans hmin)
  refine ⟨T, b, ht, ?_, hb, hr⟩
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hc

end HD01.Res
end
end
