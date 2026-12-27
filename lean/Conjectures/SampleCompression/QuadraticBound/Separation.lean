import Conjectures.SampleCompression.QuadraticBound.MenuSeed

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.Separation

open Finset SampleCompression.Potential SampleCompression.MenuSeed
open SampleCompression.Compactness

noncomputable section
open scoped Classical

variable {I X M : Type}

private theorem slope {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ 2 * t * a + t ^ 2 * b) : 0 ≤ a := by
  by_contra! neg
  let t := min 1 (-a / (b + 1))
  have bp : 0 < b + 1 := by linarith
  have pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr neg) bp)
  have small : t * (b + 1) ≤ -a := (le_div_iff₀ bp).mp (min_le_right _ _)
  have dir : 2 * a + t * b < 0 := by linarith only [small, neg, pos]
  have bad := mul_neg_of_pos_of_neg pos dir
  linarith only [bad, h t pos (min_le_left _ _)]

private theorem pos_sq {x y z t : ℝ}
    (h : z ≤ (1 - t) * x + t * y) :
    max z 0 ^ 2 ≤ (max x 0 + t * (y - x)) ^ 2 := by
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_left hz]
    have l : z ≤ max x 0 + t * (y - x) := by linarith only [h, le_max_left x (0 : ℝ)]
    exact (sq_le_sq₀ hz (hz.trans l)).mpr l

theorem separate [TopologicalSpace M] [Fintype X] {s : Set M}
    (hs : IsCompact s) (hne : s.Nonempty) (f : X → M → ℝ)
    (hc : ∀ i, Continuous (f i))
    (mix : ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ z ∈ s, ∀ i, f i z ≤ (1-t) * f i x + t * f i y)
    (bad : ∀ x ∈ s, ∃ i, 0 < f i x) :
    ∃ p : Law X, ∀ y ∈ s, 0 < ∑ i, p.prob i * f i y := by
  let F : M → ℝ := fun x => ∑ i, max (f i x) 0 ^ 2
  have cont : Continuous F :=
    continuous_finsetSum _ fun i _ => ((hc i).max continuous_const).pow 2
  obtain ⟨x, hx, minx⟩ := hs.exists_isMinOn hne cont.continuousOn
  let u : X → ℝ := fun i => max (f i x) 0
  obtain ⟨j, hj⟩ := bad x hx
  have pos : 0 < u j := hj.trans_le (le_max_left _ _)
  have nn : ∀ i, 0 ≤ u i := fun i => le_max_right _ _
  have hm := mass_pos nn pos
  refine ⟨normalized u nn hm, ?_⟩
  intro y hy
  let v : X → ℝ := fun i => f i y - f i x
  have grad : 0 ≤ ∑ i, u i * v i := by
    apply slope (b := ∑ i, v i ^ 2) (sum_nonneg fun _ _ => sq_nonneg _)
    intro t ht ht'
    obtain ⟨z, hz, bound⟩ := mix x hx y hy t ht.le ht'
    have h1 : F x ≤ ∑ i, (u i + t * v i) ^ 2 :=
      (minx hz).trans (sum_le_sum fun i _ => pos_sq (bound i))
    have h2 : (∑ i, (u i + t * v i) ^ 2) =
        F x + (2 * t * (∑ i, u i * v i) + t ^ 2 * ∑ i, v i ^ 2) := by
      unfold F
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold u
      ring
    rw [h2] at h1
    linarith only [h1]
  have dot : 0 < ∑ i, u i * f i x := by
    apply sum_pos' _ ⟨j, mem_univ _, mul_pos pos hj⟩
    intro i _
    rcases le_total (f i x) 0 with he | he
    · simp [u, max_eq_right he]
    · exact mul_nonneg (nn i) he
  have diff : 0 ≤ (∑ i, u i * f i y) - ∑ i, u i * f i x := by
    simpa only [v, mul_sub, sum_sub_distrib] using grad
  change 0 < ∑ i, normLaw u i * f i y
  have scale := weighted_sum nn (fun i => f i y)
  apply pos_of_mul_pos_right _ hm.le
  rw [scale]
  exact dot.trans_le (sub_nonneg.mp diff)

section Minimax

variable [Fintype I]

def atom (i : I) : Law I where
  prob j := if j = i then 1 else 0
  nonneg j := by split <;> simp
  total := by simp

def mix (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) (p q : Law I) : Law I where
  prob i := (1-t) * p.prob i + t * q.prob i
  nonneg i := add_nonneg (mul_nonneg (sub_nonneg.mpr hi) (p.nonneg i))
    (mul_nonneg lo (q.nonneg i))
  total := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, p.total, q.total]; ring

theorem prob_cont (i : I) : Continuous fun p : Law I => p.prob i :=
  (continuous_apply i).comp (show Continuous (fun p : Law I => p.prob) from
    continuous_induced_dom)

theorem minimax [Nonempty I] [Fintype X] (cost : I → X → ℝ) {ε : ℝ}
    (weighted : ∀ α : Law X, ∃ i, ∑ x, α.prob x * cost i x ≤ ε) :
    ∃ π : Law I, ∀ x, ∑ i, π.prob i * cost i x ≤ ε := by
  let f (x : X) (p : Law I) := (∑ i, p.prob i * cost i x) - ε
  have hc (x : X) : Continuous (f x) :=
    (continuous_finsetSum _ fun i _ => (prob_cont i).mul continuous_const).sub continuous_const
  have cv : ∀ p ∈ (Set.univ : Set (Law I)), ∀ q ∈ (Set.univ : Set (Law I)),
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ r ∈ (Set.univ : Set (Law I)), ∀ x, f x r ≤ (1-t) * f x p + t * f x q := by
    intro p _ q _ t lo hi
    refine ⟨mix t lo hi p q, Set.mem_univ _, ?_⟩
    intro x
    simp only [f, mix, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    exact le_of_eq (by ring)
  by_contra! bad
  have fail : ∀ p ∈ (Set.univ : Set (Law I)), ∃ x, 0 < f x p := by
    intro p _
    obtain ⟨x, hx⟩ := bad p
    exact ⟨x, sub_pos.mpr hx⟩
  obtain ⟨α, all⟩ := separate isCompact_univ
    ⟨atom (Classical.arbitrary I), Set.mem_univ _⟩ f hc cv fail
  obtain ⟨i, hi⟩ := weighted α
  have test := all (atom i) (Set.mem_univ _)
  simp [f, atom, mul_sub, sum_sub_distrib, ← sum_mul, α.total] at test
  exact (not_lt_of_ge hi) test

theorem load0 [Nonempty I] [Fintype X] {H : Type} [Fintype H]
    (q : Law H) (eval : H → X → Bool) (f : I → H → H) {ε : ℝ}
    (weighted : ∀ α : Law X, ∃ i, (∑ h, q.prob h *
      ∑ x, if eval (f i h) x = eval h x then 0 else α.prob x) ≤ ε) :
    ∃ π : Law I, ∀ x, (∑ h, ∑ i, if eval (f i h) x = eval h x
      then 0 else q.prob h * π.prob i) ≤ ε := by
  let cost (i : I) (x : X) := ∑ h, if eval (f i h) x = eval h x then 0 else q.prob h
  have w : ∀ α : Law X, ∃ i, ∑ x, α.prob x * cost i x ≤ ε := by
    intro α
    obtain ⟨i, hi⟩ := weighted α
    refine ⟨i, le_trans (le_of_eq ?_) hi⟩
    simp only [cost, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    simp only [mul_comm]
  obtain ⟨π, bound⟩ := minimax cost w
  refine ⟨π, ?_⟩
  intro x
  apply le_trans _ (bound x)
  rw [sum_comm]
  simp only [cost, mul_sum, mul_ite, mul_zero]
  simp only [mul_comm, le_refl]

end Minimax

theorem prices [TopologicalSpace M] [Fintype X] {s : Set M} (hs : IsCompact s)
    (cost : X → M → ℝ) (reward : M → ℝ) {δ L : ℝ} (hδ : 0 < δ)
    (cc : ∀ i, Continuous (cost i)) (cr : Continuous reward)
    (cv : ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ z ∈ s, (∀ i, cost i z ≤ (1-t) * cost i x + t * cost i y) ∧
        (1-t) * reward x + t * reward y ≤ reward z)
    {e : M} (he : e ∈ s) (zero : ∀ i, cost i e = 0) (base : 0 ≤ reward e)
    (bad : ∀ y ∈ s, (∀ i, cost i y ≤ δ) → reward y < L) :
    ∃ v : X → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i) * δ ≤ L ∧
      ∀ y ∈ s, reward y ≤ L + ∑ i, v i * (cost i y - δ) := by
  let f : Option X → M → ℝ
    | none => fun y => L - reward y
    | some i => fun y => cost i y - δ
  have cont : ∀ j, Continuous (f j)
    | none => continuous_const.sub cr
    | some i => (cc i).sub continuous_const
  have step : ∀ x ∈ s, ∀ y ∈ s, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ∃ z ∈ s, ∀ j, f j z ≤ (1-t) * f j x + t * f j y := by
    intro x hx y hy t lo hi
    obtain ⟨z, hz, co, re⟩ := cv x hx y hy t lo hi
    refine ⟨z, hz, ?_⟩
    intro j
    cases j with
    | none => simp only [f]; linarith only [re]
    | some i => simp only [f]; linarith only [co i]
  have fail : ∀ x ∈ s, ∃ j, 0 < f j x := by
    intro x hx
    by_cases feas : ∀ i, cost i x ≤ δ
    · exact ⟨none, sub_pos.mpr (bad x hx feas)⟩
    push Not at feas
    obtain ⟨i, hi⟩ := feas
    exact ⟨some i, sub_pos.mpr hi⟩
  obtain ⟨p, sep⟩ := separate hs ⟨e, he⟩ f cont step fail
  have linear (y) (hy : y ∈ s) :
      0 < p.prob none * (L - reward y) + ∑ i, p.prob (some i) * (cost i y - δ) := by
    have h := sep y hy
    rw [Fintype.sum_option] at h
    exact h
  have pos : 0 < p.prob none := by
    rcases (p.nonneg none).eq_or_lt with hz | hp
    · have test := linear e he
      simp only [← hz, zero_mul, zero_add, zero, zero_sub] at test
      exact False.elim ((not_lt_of_ge (sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (p.nonneg (some i)) (neg_nonpos.mpr hδ.le))) test)
    · exact hp
  let v : X → ℝ := fun i => p.prob (some i) / p.prob none
  have charge (y) (hy : y ∈ s) : reward y ≤ L + ∑ i, v i * (cost i y - δ) := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_add, mul_sum]
    have cancel (i) : p.prob none * (v i * (cost i y - δ)) =
        p.prob (some i) * (cost i y - δ) := by
      rw [← mul_assoc, show p.prob none * v i = p.prob (some i) from
        mul_div_cancel₀ _ pos.ne']
    simp only [cancel]
    linarith only [linear y hy]
  refine ⟨v, fun i => div_nonneg (p.nonneg _) pos.le, ?_, charge⟩
  have h := charge e he
  simp only [zero, zero_sub, mul_neg, sum_neg_distrib, ← sum_mul] at h
  linarith only [h, base]

section Kernels

variable {H Y Z : Type} [Fintype H]

theorem retained_compact (q : Law H) (old : H → Z) :
    IsCompact {K : Kernel H H | Retains q K old} := by
  have eq : {K : Kernel H H | Retains q K old} =
      {K | ∀ h g, 0 < q.prob h → old g ≠ old h → (K h).prob g ≤ 0} := by
    ext K
    change Retains q K old ↔ _
    exact ⟨fun keep h g hp ne => le_of_not_gt fun hg => ne (keep h g hp hg),
      fun bound h g hp hg => by_contra fun ne => (not_lt_of_ge (bound h g hp ne)) hg⟩
  rw [eq]
  simp only [Set.setOf_forall]
  exact (isClosed_iInter fun h => isClosed_iInter fun g =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le ((prob_cont g).comp (continuous_apply h)) continuous_const).isCompact

theorem retained_mix {q : Law H} {K L : Kernel H H} {old : H → Z}
    (hk : Retains q K old) (hl : Retains q L old)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    Retains q (fun h => mix t lo hi (K h) (L h)) old := by
  intro h g hp pos
  by_contra ne
  have hk' := le_of_not_gt (fun hg => ne (hk h g hp hg))
  have hl' := le_of_not_gt (fun hg => ne (hl h g hp hg))
  exact (not_lt_of_ge (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi) hk')
    (mul_nonpos_of_nonneg_of_nonpos lo hl'))) pos

def change (q : Law H) (f : H → Bool) (K : Kernel H H) : ℝ :=
  ∑ h, q.prob h * ∑ g, if f g = f h then 0 else (K h).prob g

theorem change_cont (q : Law H) (f : H → Bool) : Continuous (change q f) := by
  apply continuous_finsetSum
  intro h _
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro g _
  by_cases he : f g = f h
  · simp only [ite_eq_left he]; exact continuous_const
  · simp only [ite_eq_right he]; exact (prob_cont g).comp (continuous_apply h)

theorem change_mix (q : Law H) (f : H → Bool) (K L : Kernel H H)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    change q f (fun h => mix t lo hi (K h) (L h)) =
      (1-t) * change q f K + t * change q f L := by
  simp only [change, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro g _
  by_cases he : f g = f h <;> simp [he, mix]
  ring

theorem change_id (q : Law H) (f : H → Bool) : change q f atom = 0 := by
  apply sum_eq_zero
  intro h _
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro g _
  by_cases hg : g = h <;> simp [hg, atom]

variable [Fintype Y] [DecidableEq Y]

def observed (q : Law H) (f : H → Y) (K : Kernel H H) : ℝ :=
  ∑ h, q.prob h * entropy (push (K h).prob f)

theorem observed_cont (q : Law H) (f : H → Y) : Continuous (observed q f) := by
  apply continuous_finsetSum
  intro h _
  apply Continuous.const_mul
  apply continuous_entropy
  intro y
  apply continuous_finsetSum
  intro g _
  by_cases he : f g = y
  · simp only [cut, ite_eq_left he]; exact (prob_cont g).comp (continuous_apply h)
  · simp only [cut, ite_eq_right he]; exact continuous_const

theorem pushed_mix (p q : Law H) (f : H → Y)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (1-t) * entropy (push p.prob f) + t * entropy (push q.prob f) ≤
      entropy (push (mix t lo hi p q).prob f) := by
  simp only [entropy, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  have eq : push (mix t lo hi p q).prob f y =
      (1-t) * push p.prob f y + t * push q.prob f y := by
    simp only [push, mass, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro g _
    by_cases hg : f g = y <;> simp [hg, cut, mix]
  rw [eq]
  have conc := Real.concaveOn_negMulLog.2
    (Set.mem_Ici.mpr (Prices.push_nonneg p.nonneg f y))
    (Set.mem_Ici.mpr (Prices.push_nonneg q.nonneg f y))
    (sub_nonneg.mpr hi) lo (sub_add_cancel 1 t)
  simpa only [smul_eq_mul, Real.negMulLog_def, neg_mul, mul_neg] using conc

theorem observed_mix (q : Law H) (f : H → Y) (K L : Kernel H H)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (1-t) * observed q f K + t * observed q f L ≤
      observed q f (fun h => mix t lo hi (K h) (L h)) := by
  simp only [observed, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro h _
  rw [mul_left_comm (1-t), mul_left_comm t, ← mul_add]
  exact mul_le_mul_of_nonneg_left (pushed_mix _ _ _ lo hi) (q.nonneg h)

theorem observed_id (q : Law H) (f : H → Y) : observed q f atom = 0 := by
  apply sum_eq_zero
  intro h _
  apply mul_eq_zero_of_right
  have eq (y : Y) : push (atom h).prob f y = if f h = y then 1 else 0 := by
    unfold push mass
    rw [sum_eq_single h]
    · simp [cut, atom]
    · intro g _ ne
      simp [cut, atom, ne]
    · simp
  apply sum_eq_zero
  intro y _
  by_cases he : f h = y <;> simp [eq, he]

theorem entropy_prices [Fintype X] (q : Law H) (old : H → Z)
    (eval : X → H → Bool) (f : H → Y) {D L : ℝ} (hd : 0 < D)
    (low : ∀ K : Kernel H H, Retains q K old →
      (∀ x, change q (eval x) K ≤ 1 / D) → observed q f K < L) :
    ∃ v : X → ℝ, (∀ x, 0 ≤ v x) ∧ (∑ x, v x) ≤ L * D ∧
      ∀ K : Kernel H H, Retains q K old →
        observed q f K ≤ L + ∑ x, v x * (change q (eval x) K - 1 / D) := by
  have identity : Retains q atom old := by
    intro h g _ pos
    by_cases hg : g = h
    · rw [hg]
    · simp [atom, hg] at pos
  obtain ⟨v, nn, norm, charge⟩ :=
    prices (retained_compact q old) (fun x => change q (eval x)) (observed q f)
      (one_div_pos.mpr hd) (fun _ => change_cont q _) (observed_cont q f)
      (fun K hk R hr _ lo hi =>
        ⟨_, retained_mix hk hr lo hi, fun x => (change_mix q (eval x) K R lo hi).le,
          observed_mix q f K R lo hi⟩)
      identity (fun _ => change_id q _) (observed_id q f).ge low
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hd] at norm
  exact ⟨v, nn, norm, charge⟩

end Kernels

section Tables

variable {H : Set (X → Bool)} {S : Sample X} {n : ℕ}

abbrev Table (S : Sample X) (n : ℕ) := Fin n → ↥S

def columns (W : Table S n) : Finset ↥S := univ.image W

theorem columns_card (W : Table S n) : (columns W).card ≤ n :=
  card_image_le.trans (by simp)

def reading (W : Table S n) (h : ↥H) (j : Fin n) : Bool := h.val (W j).val.1

def restore (W : Table S n) (z : Fin n → Bool) (x : ↥S) : Bool :=
  if h : ∃ j, W j = x then z h.choose else false

theorem restore_reading (W : Table S n) :
    restore W ∘ (reading W : ↥H → _) = trace (columns W) := by
  funext h x
  by_cases hx : ∃ j, W j = x
  · have mem : x ∈ columns W := mem_image.mpr ⟨_, mem_univ _, hx.choose_spec⟩
    simp [restore, hx, reading, hx.choose_spec, trace, truncate, mem]
  · have mem : x ∉ columns W := by simpa [columns] using hx
    simp [restore, hx, trace, truncate, mem]

theorem read_trace (W : Table S n) :
    (fun z : ↥S → Bool => z ∘ W) ∘ (trace (columns W) : ↥H → _) = reading W := by
  funext h i
  have mem : W i ∈ columns W := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  simp [trace, truncate, reading, mem]

variable [Fintype ↥H]

theorem reading_entropy (W : Table S n) (q : Law ↥H) :
    entropy (push q.prob (reading W)) = entropy (marginal (columns W) q) := by
  have a := entropy_push (Prices.push_nonneg q.nonneg (trace (columns W)))
    (fun z : ↥S → Bool => z ∘ W)
  have b := entropy_push (Prices.push_nonneg q.nonneg (reading W)) (restore W)
  rw [push_comp, read_trace] at a
  rw [push_comp, restore_reading] at b
  exact le_antisymm a b

def NoTest (q : Law ↥H) (P : Finset ↥S) (n : ℕ) (D L : ℝ) : Prop :=
  ¬ ∃ (V : Finset ↥S) (K : Kernel ↥H ↥H), V.card ≤ n ∧
    Retains q K (trace P) ∧ (∀ x : ↥S, movement q K x ≤ 1 / D) ∧
    L ≤ ∑ h, q.prob h * entropy (marginal V (K h))

theorem table_prices {q : Law ↥H} {P : Finset ↥S} {D L : ℝ}
    (hd : 0 < D) (no : NoTest q P n D L) :
    ∃ v : Table S n → ↥S → ℝ, ∀ W, (∀ x, 0 ≤ v W x) ∧
      (∑ x, v W x) ≤ L * D ∧
      ∀ K : Kernel ↥H ↥H, Retains q K (trace P) →
        (∑ h, q.prob h * entropy (push (K h).prob (reading W))) ≤
          L + ∑ x, v W x * (movement q K x - 1 / D) := by
  let eval (x : ↥S) (h : ↥H) := h.val x.val.1
  have low (W : Table S n) (K : Kernel ↥H ↥H) (keep : Retains q K (trace P))
      (small : ∀ x, change q (eval x) K ≤ 1 / D) :
      observed q (reading W) K < L := by
    unfold observed
    simp only [reading_entropy]
    exact lt_of_not_ge fun high => no ⟨columns W, K, columns_card W, keep, small, high⟩
  have pick (W : Table S n) := entropy_prices q (trace P) eval (reading W) hd (low W)
  exact ⟨fun W => (pick W).choose, fun W => (pick W).choose_spec⟩

end Tables

section Representatives

open SampleCompression.Menu

variable {H : Set (X → Bool)} {S : Sample X} {n : ℕ} [Finite X]
variable {rank : (X → Bool) → ℕ} (inj : Set.InjOn rank H)
    (P : Finset ↥S)

def first (W : Table S n) (h : ↥H) : ↥H :=
  let a := (firstRows_unique inj (positions (P ∪ columns W)) h.property).exists
  ⟨a.choose, (mem_firstRows.mp a.choose_spec.1).1⟩

theorem first_spec (W : Table S n) (h : ↥H) :
    (first inj P W h).val ∈ firstRows H rank (positions (P ∪ columns W)) ∧
      ∀ x ∈ positions (P ∪ columns W), (first inj P W h).val x = h.val x :=
  (firstRows_unique inj (positions (P ∪ columns W)) h.property).exists.choose_spec

theorem first_agrees (W : Table S n) (h : ↥H) (x : ↥S) (hx : x ∈ P ∪ columns W) :
    (first inj P W h).val x.val.1 = h.val x.val.1 :=
  (first_spec inj P W h).2 _ (mem_image.mpr ⟨x, hx, rfl⟩)

variable [Fintype ↥H] (q : Law ↥H)

def Weighted (n : ℕ) (ε : ℝ) : Prop :=
  ∀ α : Law ↥S, ∃ W : Table S n, (∑ h, q.prob h *
    ∑ x : ↥S, if (first inj P W h).val x.val.1 = h.val x.val.1 then 0 else α.prob x) ≤ ε

def Loads (π : Law (Table S n)) (ε : ℝ) : Prop :=
  ∀ x : ↥S, (∑ h, ∑ W, if (first inj P W h).val x.val.1 = h.val x.val.1
    then 0 else q.prob h * π.prob W) ≤ ε

theorem weighted_to_load0 {ε : ℝ} (hn : S.Nonempty) (w : Weighted inj P q n ε) :
    ∃ π : Law (Table S n), Loads inj P q π ε := by
  obtain ⟨a, ha⟩ := hn
  letI : Nonempty (Table S n) := ⟨fun _ => ⟨a, ha⟩⟩
  exact load0 q (fun h (x : ↥S) => h.val x.val.1) (first inj P) w

def disagreement (W : Table S n) (x : ↥S) : ℝ :=
  ∑ h, if (first inj P W h).val x.val.1 = h.val x.val.1 then 0 else q.prob h

theorem menu_or_hit (W : Table S n) (accurate : (model H S).Accurate q (1 / 32)) :
    OnMenu H rank (P ∪ columns W) ∨ ∃ x : ↥S, 1 / 8 ≤ disagreement inj P q W x := by
  let K : Kernel ↥H ↥H := fun h => atom (first inj P W h)
  by_cases success : (model H S).Accurate (output q K) (1 / 4)
  · refine Or.inl ⟨output q K, success, ?_⟩
    intro g hg
    obtain ⟨h, _, pos⟩ := exists_ne_zero_of_sum_ne_zero hg.ne'
    have he : g = first inj P W h := by
      by_contra bad
      exact pos (by simp [K, atom, bad])
    exact he.symm ▸ (first_spec inj P W h).1
  · unfold Reduction.Model.Accurate at success
    push Not at success
    obtain ⟨x, hx⟩ := success
    refine Or.inr ⟨x, ?_⟩
    have eq : movement q K x = disagreement inj P q W x := by
      apply sum_congr rfl
      intro h _
      rw [sum_eq_single (first inj P W h)]
      · simp [K, atom, mul_ite]
      · intro g _ ne
        simp [K, atom, ne]
      · simp
    change 1 / 4 < error (output q K) x at hx
    have old : error q x ≤ 1 / 32 := accurate x
    linarith only [error_move q K x, old, hx, eq]

theorem Loads.index_bound {π : Law (Table S n)} {ε : ℝ} (load : Loads inj P q π ε)
    (W : Table S n) (x : ↥S) (hit : 1 / 8 ≤ disagreement inj P q W x) :
    π.prob W ≤ 8 * ε := by
  have h := load x
  rw [sum_comm] at h
  have cap := (single_le_sum (fun i _ => sum_nonneg fun j _ => by
    split
    · exact le_rfl
    · exact mul_nonneg (q.nonneg j) (π.nonneg i)) (mem_univ W)).trans h
  have hi : disagreement inj P q W x * π.prob W ≤ ε := by
    simpa only [disagreement, sum_mul, ite_mul, zero_mul] using cap
  linarith only [hi, mul_le_mul_of_nonneg_right hit (π.nonneg W)]

def actions (π : Law (Table S n)) (test : Table S n → ↥S) :
    Finset (↥H × Table S n) :=
  univ.filter fun a => 0 < q.prob a.1 ∧ 0 < π.prob a.2 ∧
    (first inj P a.2 a.1).val (test a.2).val.1 ≠ a.1.val (test a.2).val.1

def changes (a : ↥H × Table S n) : Finset ↥S :=
  univ.filter fun x => (first inj P a.2 a.1).val x.val.1 ≠ a.1.val x.val.1

omit [Finite X] in
def pairWeight (π : Law (Table S n)) (a : ↥H × Table S n) : ℝ := q.prob a.1 * π.prob a.2

variable (π : Law (Table S n)) (test : Table S n → ↥S)

theorem action_spec {a : ↥H × Table S n} (ha : a ∈ actions inj P q π test) :
    0 < q.prob a.1 ∧ 0 < π.prob a.2 ∧ test a.2 ∈ changes inj P a ∧
      Disjoint P (changes inj P a) := by
  obtain ⟨_, hp, hi, ne⟩ := mem_filter.mp ha
  refine ⟨hp, hi, mem_filter.mpr ⟨mem_univ _, ne⟩, disjoint_left.mpr ?_⟩
  intro x hx hx'
  exact (mem_filter.mp hx').2 (first_agrees inj P a.2 a.1 x (mem_union_left _ hx))

theorem action_mass :
    (∑ a ∈ actions inj P q π test, pairWeight q π a) =
      ∑ i, disagreement inj P q i (test i) * π.prob i := by
  rw [actions, sum_filter, Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro i _
  rw [disagreement, sum_mul]
  apply sum_congr rfl
  intro h _
  rcases (q.nonneg h).eq_or_lt with hz | hp
  · simp [← hz]
  rcases (π.nonneg i).eq_or_lt with hz | hi
  · simp [← hz]
  by_cases he : (first inj P i h).val (test i).val.1 = h.val (test i).val.1 <;>
    simp [pairWeight, hp, hi, he]

theorem action_lower (hit : ∀ i, 1 / 8 ≤ disagreement inj P q i (test i)) :
    1 / 8 ≤ ∑ a ∈ actions inj P q π test, pairWeight q π a := by
  rw [action_mass]
  have lower := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_right (hit i) (π.nonneg i)
  rwa [← mul_sum, π.total, mul_one] at lower

theorem action_upper : (∑ a ∈ actions inj P q π test, pairWeight q π a) ≤ 1 := by
  calc
    _ ≤ ∑ a, pairWeight q π a := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun a _ _ => mul_nonneg (q.nonneg _) (π.nonneg _)
    _ = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [pairWeight, ← mul_sum, π.total, mul_one, q.total]

theorem action_load {ε : ℝ} (load : Loads inj P q π ε) (x : ↥S) :
    (∑ a ∈ actions inj P q π test,
      if x ∈ changes inj P a then pairWeight q π a else 0) ≤ ε := by
  calc
    _ ≤ ∑ a, if x ∈ changes inj P a then pairWeight q π a else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => by
        split
        · exact mul_nonneg (q.nonneg _) (π.nonneg _)
        · exact le_rfl
    _ ≤ ε := by
      rw [Fintype.sum_prod_type]
      simpa only [changes, mem_filter, mem_univ, true_and, ite_not, pairWeight] using load x

theorem menu_or_actions {ε : ℝ} (hn : S.Nonempty) (acc : (model H S).Accurate q (1 / 32))
    (w : Weighted inj P q n ε) :
    (∃ V : Finset ↥S, V.card ≤ n ∧ OnMenu H rank (P ∪ V)) ∨
    (∃ (π : Law (Table S n)) (test : Table S n → ↥S), Loads inj P q π ε ∧
      (∀ i, 1 / 8 ≤ disagreement inj P q i (test i)) ∧
      (∀ i, π.prob i ≤ 8 * ε) ∧
      1 / 8 ≤ (∑ a ∈ actions inj P q π test, pairWeight q π a) ∧
      (∑ a ∈ actions inj P q π test, pairWeight q π a) ≤ 1 ∧
      ∀ x : ↥S, (∑ a ∈ actions inj P q π test,
        if x ∈ changes inj P a then pairWeight q π a else 0) ≤ ε) := by
  obtain ⟨p, load⟩ := weighted_to_load0 inj P q hn w
  by_cases ok : ∃ W : Table S n, OnMenu H rank (P ∪ columns W)
  · obtain ⟨W, hw⟩ := ok
    exact Or.inl ⟨_, columns_card _, hw⟩
  have hits (W : Table S n) : ∃ x, 1 / 8 ≤ disagreement inj P q W x :=
    (menu_or_hit inj P q W acc).resolve_left fun hw => ok ⟨W, hw⟩
  let x := fun W => (hits W).choose
  have hx := fun W => (hits W).choose_spec
  exact Or.inr ⟨p, x, load, hx, fun i => Loads.index_bound inj P q load i _ (hx i),
    action_lower inj P q p x hx, action_upper inj P q p x, action_load inj P q p x load⟩

end Representatives

theorem noTest_of_no_witness {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {P : Finset ↥S} {q : Law ↥H} {n tests : ℕ} {D L gain : ℝ}
    (fit : n ≤ tests) (enough : gain ≤ L)
    (none : ¬ ∃ (V : Finset ↥S) (K : Kernel ↥H ↥H), V.card ≤ tests ∧
      Retains q K (trace P) ∧ (∀ x : ↥S, movement q K x ≤ 1 / D) ∧
      gain ≤ ∑ h, q.prob h * entropy (marginal V (K h))) :
    NoTest q P n D L := by
  rintro ⟨V, K, len, keep, move, entropy⟩
  exact none ⟨V, K, len.trans fit, keep, move, enough.trans entropy⟩

end
end SampleCompression.Separation
