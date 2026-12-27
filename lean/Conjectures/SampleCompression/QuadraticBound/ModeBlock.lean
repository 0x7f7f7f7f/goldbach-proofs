import Conjectures.SampleCompression.QuadraticBound.Block
import Conjectures.SampleCompression.QuadraticBound.Modes
import Conjectures.SampleCompression.QuadraticBound.Hit

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.ModeBlock

open Finset SampleCompression.Modes SampleCompression.ActivationPrices
open SampleCompression.Score SampleCompression.Block SampleCompression.Contraction

variable {A I X : Type*} [DecidableEq A] [DecidableEq I]

def change {n : ℕ} (b : Bool) (u : Slot n) (x : ℝ) : ℝ :=
  if 1 ≤ x then 1 else if b then 2 * chance (2 * x) (cell u) else 0

variable {n : ℕ}

lemma below_mono (u : Slot n) : Monotone (fun x => chance x (cell u)) := by
  intro x y hxy
  have w := (cell_proper u).width_pos
  apply div_le_div_of_nonneg_right _ (by positivity)
  change min (cell u).hi x - min (cell u).lo x ≤ min (cell u).hi y - min (cell u).lo y
  by_cases h : x ≤ (cell u).lo
  · rw [min_eq_right (h.trans (cell_proper u).2.1.le), min_eq_right h, sub_self]
    exact sub_nonneg.mpr (min_le_min_right y (cell_proper u).2.1.le)
  · have h' := le_of_not_ge h
    rw [min_eq_left h', min_eq_left (h'.trans hxy)]
    exact sub_le_sub_right (min_le_min_left _ hxy) _

lemma change_mono (b : Bool) (u : Slot n) : Monotone (change b u) := by
  intro x y h
  unfold change
  by_cases hx : 1 ≤ x
  · rw [ite_eq_left hx, ite_eq_left (hx.trans h)]
  rw [ite_eq_right hx]
  by_cases hy : 1 ≤ y
  · rw [ite_eq_left hy]
    split
    · linarith only [(chance_bounds (cell_proper u) (2 * x)).2]
    · exact zero_le_one
  rw [ite_eq_right hy]
  cases b
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (below_mono u (by linarith : 2 * x ≤ 2 * y)) (by norm_num)

@[simp] lemma change_one (b : Bool) (u : Slot n) : change b u 1 = 1 := by simp [change]

@[simp] lemma change_zero (b : Bool) (u : Slot n) : change b u 0 = 0 := by
  have h := cell_proper u
  simp [change, chance, lengthBelow, part, min_eq_right h.1,
    min_eq_right (h.1.trans h.2.1.le)]

lemma change_avg (n : ℕ) {x : ℝ} (hx : x = 1 ∨ x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    avg coin (fun b => avg (prior n) (fun u => change b u x)) = x := by
  rcases hx with rfl | ⟨hl, hu⟩
  · simp
  have h : ¬1 ≤ x := by linarith
  have e := activation n (by linarith : 0 ≤ 2 * x) (by linarith)
  rw [avg, Fintype.sum_bool]
  simp only [change, ite_eq_right h, coin, if_true, Bool.false_eq_true, if_false, avg_mul, e, avg_const]
  ring

private lemma fold_map {s : Finset A} {r t : A → ℝ} {f : ℝ → ℝ}
    (hf : Monotone f) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (eq : ∀ a ∈ s, t a = f (r a)) :
    s.fold min 1 t = f (s.fold min 1 r) ∧ s.fold max 0 t = f (s.fold max 0 r) := by
  induction s using Finset.induction_on with
  | empty => simp [h0, h1]
  | @insert a s ha ih =>
    obtain ⟨l, u⟩ := ih (fun j hj => eq _ (mem_insert_of_mem hj))
    simp only [fold_insert ha, eq a (mem_insert_self _ _), l, u, hf.map_min, hf.map_max, and_self]

private lemma fold_bounds (s : Finset A) {r : A → ℝ}
    (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (s.fold min 1 r = 1 ∨ s.fold min 1 r ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
    s.fold max 0 r ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [fold_insert ha, fold_insert ha]
    refine ⟨Or.inr ⟨le_min (hr a).1 ?_, (min_le_left _ _).trans (hr a).2⟩,
      le_max_of_le_left (hr a).1, max_le (hr a).2 ih.2.2⟩
    rcases ih.1 with h | h
    · rw [h]; exact zero_le_one
    · exact h.1

lemma interval_avg (n : ℕ) (g : A → I) (r : A → ℝ) (s t : Finset A) (j : I)
    (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    avg coin (fun b => avg (prior n) (fun u =>
      max 0 (change b u (hi g r s j) - change b u (lo g r t j)))) =
      interval g r s t j := by
  have hu := (fold_bounds (s.filter (fun a => g a = j)) hr).1
  have hl := (fold_bounds (t.filter (fun a => g a = j)) hr).2
  unfold interval
  rcases le_total (hi g r s j) (lo g r t j) with h | h
  · have h' (b : Bool) (u : Slot n) :=
      max_eq_left (sub_nonpos.mpr (change_mono b u h))
    simp only [h', avg_const, max_eq_left (sub_nonpos.mpr h)]
  · have h' (b : Bool) (u : Slot n) :=
      max_eq_right (sub_nonneg.mpr (change_mono b u h))
    simp only [h', avg_sub, max_eq_right (sub_nonneg.mpr h)]
    unfold hi lo
    rw [change_avg n hu, change_avg n (Or.inr hl)]

variable [Fintype I]

lemma avg_prod {U : Type*} [Fintype U] (p : Law U) (f : I → U → ℝ) :
    avg (productLaw (fun _ : I => p)) (fun w => ∏ j, f j (w j)) =
    ∏ j, avg p (f j) := by
  simp only [avg, productLaw, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun j u => p.prob u * f j u)).symm

lemma coin_prod (f : I → Bool → ℝ) :
    avg (fair I) (fun w => ∏ j, f j (w j)) = ∏ j, avg coin (f j) := by
  rw [← iid_coin_eq_fair]
  exact avg_prod coin f

variable [Fintype A]

def restFactor (g : A → I) (r : A → ℝ) (i : I) (w : Finset A)
    (j : I) (b : Bool) (u : Slot n) :=
  if j = i then 1 else
    max 0 (change b u (hi g r w j) - change b u (lo g r (univ \ w) j))

def rest (g : A → I) (r : A → ℝ) (i : I) (w : Finset A)
    (b : I → Bool) (u : I → Slot n) :=
  ∏ j, restFactor g r i w j (b j) (u j)

def others (g : A → I) (r : A → ℝ) (i : I) (w : Finset A) :=
  ∏ j ∈ univ.erase i, interval g r w (univ \ w) j

theorem rest_avg (n : ℕ) (g : A → I) (r : A → ℝ) (i : I) (w : Finset A)
    (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    avg (productLaw (fun _ : I => Block.prior n)) (maskMean (rest g r i w)) =
      others g r i w := by
  rw [avg_maskMean]
  have aux (b : I → Bool) := avg_prod (Block.prior n) (fun j => restFactor g r i w j (b j))
  unfold rest at *
  simp only [aux]
  rw [coin_prod (fun j v => avg (Block.prior n) (restFactor g r i w j v))]
  rw [← prod_erase_mul _ _ (mem_univ i)]
  have same : avg coin (fun v => avg (Block.prior n) (restFactor g r i w i v)) = 1 := by
    unfold restFactor
    simp
  rw [same, mul_one]
  refine prod_congr rfl (fun j hj => ?_)
  have hji := (mem_erase.mp hj).1
  unfold restFactor
  simp only [ite_eq_right hji]
  exact interval_avg _ _ _ _ _ _ hr

def tests (g : A → I) (i : I) := (univ.filter (fun a => g a = i)).toList

def bits (g : A → I) (i : I) (w : Finset A) :=
  (tests g i).map (fun a => decide (a ∈ w))

def cost (g : A → I) (r : A → ℝ) (i : I) (f : Finset A → ℝ) (z : List Bool)
    (b : I → Bool) (u : I → Slot n) :=
  ∑ w, (if z = bits g i w then (1 : ℝ) else 0) * (f w * rest g r i w b u)

theorem cost_respects (n : ℕ) (g : A → I) (r : A → ℝ) (i : I) (f : Finset A → ℝ) (z : List Bool) :
    RespectsMask (A := fun _ => Slot n) (cost g r i f z) := by
  intro b u v h
  have same (w : Finset A) : rest g r i w b u = rest g r i w b v := by
    refine prod_congr rfl (fun j _ => ?_)
    cases hj : b j with
    | false => simp [restFactor, change]
    | true => rw [h j hj]
  simp only [cost, same]

omit [Fintype I] in
private theorem deterministic {g : A → I} {i : I} {w : Finset A} {t : A → ℝ}
    (h : ∀ a, g a = i → t a = if a ∈ w then 1 else 0) :
    interval g t w (univ \ w) i = 1 := by
  have yes : hi g t w i = 1 := by
    let s := w.filter (fun a => g a = i)
    have h' (a : A) (ha : a ∈ s) : t a = 1 := by
      obtain ⟨mem, eq⟩ := mem_filter.mp ha
      rw [h a eq, ite_eq_left mem]
    change s.fold min 1 t = 1
    clear_value s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [fold_insert ha, h' a (mem_insert_self _ _), ih (fun a h => h' a (mem_insert_of_mem h)),
        min_self]
  have no : lo g t (univ \ w) i = 0 := by
    let s := (univ \ w).filter (fun a => g a = i)
    have h' (a : A) (ha : a ∈ s) : t a = 0 := by
      obtain ⟨mem, eq⟩ := mem_filter.mp ha
      rw [h a eq, ite_eq_right (mem_sdiff.mp mem).2]
    change s.fold max 0 t = 0
    clear_value s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [fold_insert ha, h' a (mem_insert_self _ _), ih (fun a h => h' a (mem_insert_of_mem h)),
        max_self]
  simp only [interval, yes, no]
  norm_num

private theorem rest_law (g : A → I) (r : A → ℝ) (i : I) (w₀ : Finset A)
    (b : I → Bool) (u : I → Slot n) :
    ∃ t : A → ℝ, ∀ w, bits g i w₀ = bits g i w → rest g r i w b u = prob g t w := by
  let t := fun a => if g a = i then (if a ∈ w₀ then (1 : ℝ) else 0)
    else change (b (g a)) (u (g a)) (r a)
  refine ⟨t, fun w h => ?_⟩
  unfold bits at h
  have own : interval g t w (univ \ w) i = 1 := by
    apply deterministic
    intro a ha
    have he := List.map_inj_left.mp h a (by simp [tests, ha])
    have same : a ∈ w₀ ↔ a ∈ w := by simpa using he
    simp only [t, ite_eq_left ha, same]
  unfold rest prob volume
  refine prod_congr rfl (fun j _ => ?_)
  by_cases hj : j = i
  · subst j
    simp [restFactor, own]
  have aux (s : Finset A) :
      hi g t s j = change (b j) (u j) (hi g r s j) ∧
      lo g t s j = change (b j) (u j) (lo g r s j) := by
    apply fold_map (change_mono _ _) (change_zero _ _) (change_one _ _)
    intro a ha
    simp only [t, (mem_filter.mp ha).2, ite_eq_right hj]
  rw [restFactor, ite_eq_right hj, interval, (aux w).1, (aux _).2]

theorem cost_bounded (g : A → I) (r : A → ℝ) (i : I) (f : Finset A → ℝ)
    (hf : ∀ w, f w ∈ Set.Icc (0 : ℝ) 1)
    (z : List Bool) (b : I → Bool) (u : I → Slot n) :
    cost g r i f z b u ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases occurs : ∃ w, z = bits g i w
  · obtain ⟨w₀, rfl⟩ := occurs
    obtain ⟨t, law⟩ := rest_law g r i w₀ b u
    constructor
    · refine sum_nonneg (fun w _ => ?_)
      split
      · next h =>
        rw [law w h, one_mul]
        exact mul_nonneg (hf w).1 (prob_nonneg _ _ _)
      · simp
    · apply le_trans _ (prob_total g t).le
      refine sum_le_sum (fun w _ => ?_)
      split
      · next h =>
        rw [law w h, one_mul]
        exact mul_le_of_le_one_left (prob_nonneg _ _ _) (hf w).2
      · rw [zero_mul]
        exact prob_nonneg _ _ _
  · have hm : ∀ w, z ≠ bits g i w := fun w h => occurs ⟨w, h⟩
    simp [cost, hm]

private lemma split_true (x y v H L : ℝ) :
    max 0 (min (min y v) H - max (min x v) L) =
    max 0 (min y (min v H) - max x L) := by
  rw [min_assoc]
  rcases le_total x v with h | h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have l : min y (min v H) ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  rw [max_eq_left (sub_nonpos.mpr (l.trans (le_max_left _ _))),
      max_eq_left (sub_nonpos.mpr (l.trans (h.trans (le_max_left _ _))))]

private lemma split_false (x y v H L : ℝ) :
    max 0 (min (max y v) H - max (max x v) L) =
    max 0 (min y H - max x (max v L)) := by
  rw [max_assoc]
  rcases le_total v y with h | h
  · rw [max_eq_left h]
  rw [max_eq_right h]
  have l : v ≤ max x (max v L) := (le_max_left _ _).trans (le_max_right _ _)
  rw [max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans l)),
      max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (h.trans l)))]

omit [DecidableEq A] [Fintype A] in
private lemma zero_primitive (r : A → ℝ) (xs : List A) (x : ℝ) :
    primitive r xs (fun _ => 0) x = 0 := by
  induction xs generalizing x with
  | nil => simp [primitive]
  | cons _ _ ih => simp [primitive, ih]

def matchWord (w : Finset A) (xs : List A) (z : List Bool) : ℝ :=
  if z = xs.map (fun a => decide (a ∈ w)) then 1 else 0

omit [Fintype A] in
private lemma yes_upper (a : A) (r : A → ℝ) (s : Finset A) (ha : a ∉ s) :
    2 * (insert a s).fold min 1 r = min (2 * r a) (2 * s.fold min 1 r) := by
  rw [fold_insert ha]
  rcases le_total (r a) (s.fold min 1 r) with h | h
  · rw [min_eq_left h, min_eq_left (by linarith only [h])]
  · rw [min_eq_right h, min_eq_right (by linarith only [h])]

omit [Fintype A] in
private lemma no_lower (a : A) (r : A → ℝ) (s : Finset A) (ha : a ∉ s) :
    2 * (insert a s).fold max 0 r = max (2 * r a) (2 * s.fold max 0 r) := by
  rw [fold_insert ha]
  rcases le_total (r a) (s.fold max 0 r) with h | h
  · rw [max_eq_right h, max_eq_right (by linarith only [h])]
  · rw [max_eq_left h, max_eq_left (by linarith only [h])]

omit [Fintype A] in

private theorem word_mass (r : A → ℝ) (w : Finset A) (xs : List A) (nd : xs.Nodup)
    (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2)) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    primitive (fun a => 2 * r a) xs (matchWord w xs) y -
    primitive (fun a => 2 * r a) xs (matchWord w xs) x =
    max 0 (min y (2 * (xs.toFinset.filter (fun a => a ∈ w)).fold min 1 r) -
      max x (2 * (xs.toFinset.filter (fun a => a ∉ w)).fold max 0 r)) := by
  induction xs generalizing x y with
  | nil =>
    simp [primitive, matchWord, min_eq_left (by linarith : y ≤ 2), max_eq_left hx,
      max_eq_right (sub_nonneg.mpr hxy)]
  | cons a xs ih =>
    obtain ⟨fresh, nd'⟩ := List.nodup_cons.mp nd
    have low : 0 ≤ 2 * r a := by linarith only [(hr a).1]
    have high : 2 * r a ≤ 1 := by linarith only [(hr a).2]
    rw [primitive, primitive, List.toFinset_cons, filter_insert, filter_insert]
    by_cases mem : a ∈ w
    · have f : (fun z => matchWord w (a :: xs) (true :: z)) = matchWord w xs := by
        funext z
        simp [matchWord, mem]
      have g : (fun z => matchWord w (a :: xs) (false :: z)) = fun _ => 0 := by
        funext z
        simp [matchWord, mem]
      rw [f, g, zero_primitive, zero_primitive, add_zero, add_zero, ite_eq_left mem,
        ite_eq_right (not_not.mpr mem), yes_upper a r _ (by simp [fresh])]
      rw [ih nd' (le_min hx low) (min_le_min_right _ hxy) ((min_le_left _ _).trans hy)]
      exact split_true _ _ _ _ _
    · have f : (fun z => matchWord w (a :: xs) (true :: z)) = fun _ => 0 := by
        funext z
        simp [matchWord, mem]
      have g : (fun z => matchWord w (a :: xs) (false :: z)) = matchWord w xs := by
        funext z
        simp [matchWord, mem]
      rw [f, g, zero_primitive, zero_primitive, zero_add, zero_add, ite_eq_right mem,
        ite_eq_left mem, no_lower a r _ (by simp [fresh])]
      rw [ih nd' (hx.trans (le_max_left _ _)) (max_le_max_right _ hxy) (max_le hy high)]
      exact split_false _ _ _ _ _

omit [Fintype I] in
theorem active_word (g : A → I) (r : A → ℝ) (a : A) (w : Finset A)
    (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let js := tests g (g a)
    let G := primitive (fun j => 2 * r j) js (matchWord w js)
    G (2 * r a) - G 0 =
      if active w a then 2 * interval g r w (univ \ w) (g a) else 0 := by
  dsimp only
  have hu : ((tests g (g a)).toFinset.filter (fun j => j ∈ w)) =
      w.filter (fun j => g j = g a) := by
    ext j
    simp [tests, and_comm]
  have hl : ((tests g (g a)).toFinset.filter (fun j => j ∉ w)) =
      (univ \ w).filter (fun j => g j = g a) := by
    ext j
    simp [tests, and_comm]
  rw [word_mass r w (tests g (g a)) (by unfold tests; exact Finset.nodup_toList _) hr le_rfl
    (by linarith only [(hr a).1]) (by linarith only [(hr a).2]), hu, hl]
  let H := hi g r w (g a)
  let L := lo g r (univ \ w) (g a)
  change max 0 (min (2 * r a) (2 * H) - max 0 (2 * L)) =
    if active w a then 2 * max 0 (H - L) else 0
  by_cases h : a ∈ w
  · have hh : H ≤ r a :=
      (fold_min_le _).mpr (Or.inr ⟨a, by simp [h], le_rfl⟩)
    have l : 0 ≤ L := (le_fold_max _).mpr (Or.inl le_rfl)
    rw [min_eq_right (by linarith only [hh]), max_eq_right (show 0 ≤ 2 * L by linarith only [l]),
      ite_eq_left (by simp [active,h])]
    rcases le_total H L with h' | h'
    · rw [max_eq_left (by linarith only [h']), max_eq_left (by linarith only [h'])]
      ring
    · rw [max_eq_right (by linarith only [h']), max_eq_right (by linarith only [h'])]
      ring
  · have ll : r a ≤ L :=
      (le_fold_max _).mpr (Or.inr ⟨a, by simp [h], le_rfl⟩)
    rw [ite_eq_right (by simp [active,h])]
    exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans
      ((by linarith only [ll] : 2 * r a ≤ 2 * L).trans (le_max_right _ _))))

omit [DecidableEq A] [Fintype A] in
private theorem expand_price {U : Type*} [Fintype U] (xs : List A) (r : A → ℝ)
    (p : U → List Bool → ℝ) (f : U → ℝ) (x : ℝ) :
    primitive r xs (fun z => ∑ w, p w z * f w) x =
      ∑ w, primitive r xs (p w) x * f w := by
  induction xs generalizing p x with
  | nil =>
    simp only [primitive, sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  | cons j xs ih =>
    rw [primitive, ih (fun w z => p w (true :: z)), ih (fun w z => p w (false :: z))]
    simp only [primitive, add_mul, sum_add_distrib]

def doubled (r : A → ℝ) := fun a => 2 * r a

lemma price_increment (g : A → I) (r : A → ℝ) (a : A) (f : Finset A → ℝ)
    (b : I → Bool) (u : I → Slot n)
    (hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let G := wordPrimitive (doubled r) (tests g (g a)) (cost g r (g a) f) b u
    G (2 * r a) - G 0 =
      ∑ w, ((if active w a then 2 * interval g r w (univ \ w) (g a) else 0) * f w) *
        rest g r (g a) w b u := by
  let js := tests g (g a)
  have expansion (x : ℝ) :
      wordPrimitive (doubled r) js (cost g r (g a) f) b u x =
        ∑ w, primitive (doubled r) js (matchWord w js) x * (f w * rest g r (g a) w b u) :=
    expand_price js (doubled r) (fun w => matchWord w js)
      (fun w => f w * rest g r (g a) w b u) x
  dsimp only
  rw [expansion, expansion, ← sum_sub_distrib]
  refine sum_congr rfl (fun w _ => ?_)
  rw [← sub_mul, mul_assoc]
  exact congrArg (fun x => x * (f w * rest g r (g a) w b u)) (active_word g r a w hr)

theorem integrated_price (n : ℕ) (g : A → I) (r : A → ℝ) (a : A) (f : Finset A → ℝ)
    (hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let G := averagedPrice (fun _ : I => Block.prior n) (doubled r)
      (tests g (g a)) (cost g r (g a) f)
    G (2 * r a) - G 0 =
      2 * ∑ w, if active w a then prob g r w * f w else 0 := by
  dsimp only [averagedPrice]
  simp only [← avg_sub, price_increment g r a f _ _ hr]
  rw [mul_sum]
  simp only [avg_sum, avg_mul]
  refine sum_congr rfl (fun w _ => ?_)
  have h := rest_avg n g r (g a) w hr
  unfold maskMean at h
  rw [h]
  by_cases activeA : active w a
  · rw [ite_eq_left activeA, ite_eq_left activeA, prob, volume,
      ← prod_erase_mul _ _ (mem_univ (g a))]
    unfold others
    ring
  · simp only [ite_eq_right activeA, zero_mul, mul_zero]

theorem conditional_price (n : ℕ) (g : A → I) (r : A → ℝ) (a : A) (f : Finset A → ℝ)
    (hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) (1 / 2)) (hf : ∀ w, f w ∈ Set.Icc (0 : ℝ) 1)
    (a0 : 0 < 2 * r a) (a1 : 2 * r a ≤ 1) :
    avg (posterior n a0 a1) (fun j =>
      avg (productLaw (fun _ : I => Block.prior n))
        (maskMean (blockPrice (doubled r) (tests g (g a)) (cost g r (g a) f) (2 * r a) j))) =
      (∑ w, if active w a then prob g r w * f w else 0) / r a := by
  have hb := averagedPrice_bounded (fun _ : I => Block.prior n) (doubled r)
    (tests g (g a)) (cost g r (g a) f) (cost_bounded g r (g a) f hf)
  simp only [blockPrice_mean, posterior_mean hb n a0 a1, meanPrice]
  rw [integrated_price n g r a f hr]
  ring

def base (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) : Law (I → Slot n) :=
  iid I (Block.prior n)

def shifted (g : A → I) (r : A → ℝ) (u : I → Slot n) (b : I → Bool) (a : A) :=
  change (b (g a)) (u (g a)) (r a)

def fresh (g : A → I) (r : A → ℝ) (u : I → Slot n) (b : I → Bool) : Law (Finset A) where
  prob := prob g (shifted g r u b)
  nonneg := prob_nonneg _ _
  total := prob_total _ _

def kernel (g : A → I) (r : A → ℝ) (u : I → Slot n) : Law ((I → Bool) × Finset A) :=
  Hit.experiment (fair I) (fresh g r u)

def full (n : ℕ) (g : A → I) (r : A → ℝ) : Law ((I → Slot n) × (I → Bool) × Finset A) :=
  Hit.experiment (base I n) (kernel g r)

def s (g : A → I) (r : A → ℝ) (a : A) (u : I → Slot n) :=
  chance (2 * r a) (cell (u (g a)))

def reply (g : A → I) (r : A → ℝ) (a : A) (f : Finset A → ℝ)
    (j : Slot n) (b : I → Bool) (u : I → Slot n) :=
  blockPrice (doubled r) (tests g (g a)) (cost g r (g a) f) (2 * r a) j b u

def t (g : A → I) (r : A → ℝ) (a : A) (f : Finset A → ℝ) (u : I → Slot n) :=
  maskMean (reply g r a f (u (g a))) u

omit [DecidableEq A] [DecidableEq I] [Fintype I] [Fintype A] in
lemma s_range (g : A → I) (r : A → ℝ) (a : A) (u : I → Slot n) :
    s g r a u ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨lo, hi⟩ := chance_bounds (cell_proper (u (g a))) (2 * r a)
  exact ⟨lo, hi.trans (by norm_num)⟩

lemma t_range (g : A → I) (r : A → ℝ) (a : A) (f : Finset A → ℝ)
    (hf : ∀ w, f w ∈ Set.Icc (0 : ℝ) 1) (u : I → Slot n) :
    t g r a f u ∈ Set.Icc (0 : ℝ) 1 := by
  have h (b : I → Bool) : reply g r a f (u (g a)) b u ∈ Set.Icc (0 : ℝ) 1 :=
    localPrice_bounds (primitive_bounded _ _ _ (fun w => cost_bounded g r (g a) f hf w b u))
      (cell_proper (u (g a))) _
  exact ⟨le_avg (fair I) (fun b => (h b).1), avg_le (fair I) (fun b => (h b).2)⟩

omit [DecidableEq A] in
theorem coordinate {U : Type*} [Fintype U] (p : Law U) (f : U → ℝ) (i : I) :
    avg (iid I p) (fun u => f (u i)) = avg p f := by
  let F := fun j (x : U) => if j = i then f x else 1
  have h (u : I → U) : (∏ j, F j (u j)) = f (u i) := by
    simp [F, prod_ite_eq']
  have hv (j : I) (hj : j ≠ i) : avg p (F j) = 1 := by
    unfold F
    simp [hj]
  have hi : avg p (F i) = avg p f := by unfold F; simp
  have hp : avg (iid I p) (fun w => ∏ j, F j (w j)) = ∏ j, avg p (F j) := avg_prod p F
  simp only [h] at hp
  rw [hp, prod_eq_single i (fun j _ hj => hv j hj) (by simp), hi]

omit [DecidableEq A] in
theorem split_coordinate {U : Type*} [Fintype U] (p : Law U) (i : I)
    (F : U → (I → U) → ℝ)
    (away : ∀ j u v, (∀ h, h ≠ i → u h = v h) → F j u = F j v) :
    avg (iid I p) (fun u => F (u i) u) = avg p (fun j => avg (iid I p) (F j)) := by
  classical
  let pick := fun (j : U) (u : I → U) => if u i = j then (1 : ℝ) else 0
  have h (u : I → U) : F (u i) u = ∑ j, pick j u * F j u := by simp [pick]
  have hp (j : U) : avg (iid I p) (pick j) = p.prob j := by
    rw [show pick j = fun u => (fun x => if x = j then (1 : ℝ) else 0) (u i) by rfl]
    rw [coordinate p (fun x => if x = j then 1 else 0)]
    simp [avg]
  calc
    _ = avg (iid I p) (fun u => ∑ j, pick j u * F j u) := congrArg _ (funext h)
    _ = _ := by
      rw [avg_sum]
      refine sum_congr rfl (fun j _ => ?_)
      have he : avg (iid I p) (fun u => pick j u * F j u) =
          avg (iid I p) (pick j) * avg (iid I p) (F j) :=
        Hit.erased_factor (fun _ : I => p) i (pick j) (F j)
          (fun x y h => by simp [pick, h]) (away j)
      rw [he, hp]

omit [DecidableEq A] [Fintype A] in
theorem s_mean (n : ℕ) (g : A → I) (r : A → ℝ) (a : A)
    (hr : r a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    avg (base I n) (s g r a) = r a := by
  unfold base s
  rw [coordinate _ (fun j => chance (2 * r a) (cell j)),
      Block.activation n (by linarith only [hr.1]) (by linarith only [hr.2])]
  ring

theorem sign_mean (i : I) : avg (fair I) (fun b => Hit.bit (b i)) = 1 / 2 := by
  rw [← iid_coin_eq_fair, coordinate coin Hit.bit i, avg, Fintype.sum_bool]
  norm_num [coin, Hit.bit]

omit [DecidableEq A] [DecidableEq I] [Fintype I] [Fintype A] in
lemma shifted_range (g : A → I) (r : A → ℝ) (u : I → Slot n) (b : I → Bool)
    (a : A) (hr : r a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    shifted g r u b a ∈ Set.Icc (0 : ℝ) 1 := by
  have h := change_mono (b (g a)) (u (g a))
  exact ⟨by simpa only [change_zero] using! h hr.1,
         by simpa only [change_one] using! h (hr.2.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))⟩

theorem fresh_activation (g : A → I) (r : A → ℝ) (u : I → Slot n) (b : I → Bool)
    (a : A) (hr : r a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    avg (fresh g r u b) (fun w => Hit.bit (active w a)) =
      Hit.bit (b (g a)) * (2 * s g r a u) := by
  have bounds := shifted_range g r u b a hr
  have h := marginal g _ a bounds.1 bounds.2
  have eq : avg (fresh g r u b) (fun w => Hit.bit (active w a)) = shifted g r u b a := by
    apply Eq.trans _ h
    refine sum_congr rfl (fun w _ => ?_)
    cases hw : active w a <;> simp [Hit.bit, fresh, hw]
  rw [eq]
  have low : ¬1 ≤ r a := by linarith only [hr.2]
  cases hw : b (g a) <;> simp [shifted, change, low, hw, s, Hit.bit]

theorem activation (g : A → I) (r : A → ℝ) (u : I → Slot n)
    (a : A) (hr : r a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    avg (kernel g r u) (fun z => Hit.bit (active z.2 a)) = s g r a u := by
  rw [kernel, Hit.average_experiment]
  simp only [fresh_activation g r u _ a hr]
  rw [show (fun b : I → Bool => Hit.bit (b (g a)) * (2 * s g r a u)) =
      (fun b => (2 * s g r a u) * Hit.bit (b (g a))) from funext fun _ => mul_comm _ _,
      avg_mul, sign_mean]
  ring

theorem fresh_prob (g : A → I) (r : A → ℝ) (u : I → Slot n) (b : I → Bool) (w : Finset A) :
    (fresh g r u b).prob w =
      ∏ j, max 0 (change (b j) (u j) (hi g r w j) -
                    change (b j) (u j) (lo g r (univ \ w) j)) := by
  change prob g (shifted g r u b) w = _
  refine prod_congr rfl (fun j _ => ?_)
  have aux (s : Finset A) :
      hi g (shifted g r u b) s j = change (b j) (u j) (hi g r s j) ∧
      lo g (shifted g r u b) s j = change (b j) (u j) (lo g r s j) := by
    apply fold_map (change_mono _ _) (change_zero _ _) (change_one _ _)
    intro a ha
    simp only [shifted, (mem_filter.mp ha).2]
  rw [interval, (aux w).1, (aux _).2]

theorem fresh_split (g : A → I) (r : A → ℝ) (u : I → Slot n) (b : I → Bool)
    (w : Finset A) (i : I) :
    (fresh g r u b).prob w = rest g r i w b u *
      max 0 (change (b i) (u i) (hi g r w i) -
        change (b i) (u i) (lo g r (univ \ w) i)) := by
  rw [fresh_prob, ← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  rw [rest, ← prod_erase_mul _ _ (mem_univ i)]
  have same : restFactor g r i w i (b i) (u i) = 1 := by simp [restFactor]
  rw [same, mul_one]
  exact prod_congr rfl fun j hj => by rw [restFactor, ite_eq_right (mem_erase.mp hj).1]

theorem full_mode (n : ℕ) (g : A → I) (r : A → ℝ)
    (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2)) (w : Finset A) :
    avg (base I n) (fun u => avg (fair I) (fun b => (fresh g r u b).prob w)) =
      prob g r w := by
  let f (j : I) (b : Bool) (u : Slot n) :=
    max 0 (change b u (hi g r w j) - change b u (lo g r (univ \ w) j))
  rw [avg_comm]
  simp only [fresh_prob]
  have hp (b : I → Bool) :
      avg (base I n) (fun u => ∏ j, f j (b j) (u j)) =
        ∏ j, avg (Block.prior n) (f j (b j)) :=
    avg_prod (Block.prior n) (fun j => f j (b j))
  change avg (fair I) (fun b => avg (base I n) (fun u => ∏ j, f j (b j) (u j))) = _
  simp only [hp]
  rw [coin_prod (fun j b => avg (Block.prior n) (f j b))]
  exact prod_congr rfl (fun j _ => interval_avg _ g r w (univ \ w) j hr)

theorem full_avg (n : ℕ) (g : A → I) (r : A → ℝ)
    (hr : ∀ a, r a ∈ Set.Icc (0 : ℝ) (1 / 2)) (f : Finset A → ℝ) :
    avg (full n g r) (fun z => f z.2.2) = ∑ w, prob g r w * f w := by
  rw [full, Hit.average_experiment]
  simp only [kernel, Hit.average_experiment]
  have aux (u : I → Slot n) (b : I → Bool) :
      avg (fresh g r u b) f = ∑ w, f w * (fresh g r u b).prob w := by
    rw [avg]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  simp only [aux, avg_sum, avg_mul, full_mode n g r hr]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private lemma intersect (l h L H : ℝ) (lh : l ≤ h) :
    max 0 ((min h H - min l H) - (min h L - min l L)) =
      max 0 (min h H - max l L) := by
  rcases le_total H l with hx | hx
  · have h0 : min l L ≤ min h L := min_le_min_right L lh
    rw [min_eq_right (hx.trans lh), min_eq_right hx, max_eq_left (by linarith only [h0]),
      max_eq_left (sub_nonpos.mpr (hx.trans (le_max_left _ _)))]
  rw [min_eq_left hx]
  rcases le_total L l with hy | hy
  · rw [min_eq_right (hy.trans lh), min_eq_right hy, max_eq_left hy, sub_self, sub_zero]
  rw [min_eq_left hy, max_eq_right hy]
  rcases le_total L h with hz | hz
  · rw [min_eq_right hz, sub_sub_sub_cancel_right]
  · rw [min_eq_left hz, sub_sub_sub_cancel_right,
        max_eq_left (sub_nonpos.mpr (min_le_left _ _)),
        max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans hz))]

private lemma change_diff (u : Slot n) (b : Bool) {L H : ℝ} (hL : L < 1) (hH : H < 1) :
    max 0 (change b u H - change b u L) =
      Hit.bit b * (max 0 (min (cell u).hi (2 * H) - max (cell u).lo (2 * L)) /
        (cell u).width) := by
  have w := (cell_proper u).width_pos
  cases b with
  | false => simp [change, not_le.mpr hL, not_le.mpr hH, Hit.bit]
  | true =>
    have hc (x : ℝ) (hx : x < 1) :
        change true u x = (min (cell u).hi (2 * x) - min (cell u).lo (2 * x)) / (cell u).width := by
      simp only [change, ite_eq_right (not_le.mpr hx), if_true, chance, lengthBelow, part, id_eq]
      field_simp
    rw [hc H hH, hc L hL, ← sub_div, ← intersect _ _ _ _ (cell_proper u).2.1.le]
    simp only [Hit.bit, if_true, one_mul]
    have divMax (v : ℝ) :
        max 0 (v / (cell u).width) = max 0 v / (cell u).width := by
      rcases le_total v 0 with hv | hv
      · rw [max_eq_left hv, max_eq_left (div_nonpos_of_nonpos_of_nonneg hv w.le), zero_div]
      · rw [max_eq_right hv, max_eq_right (div_nonneg hv w.le)]
    exact divMax _

omit [Fintype I] in
private lemma own_part (g : A → I) (r : A → ℝ) (a : A) (w : Finset A)
    (b : Bool) (u : Slot n) (hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let js := tests g (g a)
    let G := primitive (doubled r) js (matchWord w js)
    Hit.bit (active w a) * max 0 (change b u (hi g r w (g a)) -
      change b u (lo g r (univ \ w) (g a))) =
      Hit.bit b * (part G (2 * r a) (cell u) / (cell u).width) := by
  dsimp only
  have hu : ((tests g (g a)).toFinset.filter (fun j => j ∈ w)) =
      w.filter (fun j => g j = g a) := by
    ext j
    simp [tests, and_comm]
  have hl : ((tests g (g a)).toFinset.filter (fun j => j ∉ w)) =
      (univ \ w).filter (fun j => g j = g a) := by
    ext j
    simp [tests, and_comm]
  let H := hi g r w (g a)
  let L := lo g r (univ \ w) (g a)
  have low := cell_proper u
  have h0 : 0 ≤ 2 * r a := by linarith only [(hr a).1]
  have hpart :
      part (primitive (doubled r) (tests g (g a)) (matchWord w (tests g (g a))))
          (2 * r a) (cell u) =
        max 0 (min (cell u).hi (min (2 * r a) (2 * H)) - max (cell u).lo (2 * L)) := by
    unfold part doubled
    rw [word_mass r w (tests g (g a)) (by unfold tests; exact Finset.nodup_toList _) hr
      (le_min low.1 h0) (min_le_min_right _ low.2.1.le) ((min_le_left _ _).trans low.2.2),
      hu, hl]
    exact split_true _ _ _ _ _
  rw [hpart]
  by_cases h : a ∈ w
  · have hh : H ≤ r a :=
      (fold_min_le _).mpr (Or.inr ⟨a, by simp [h], le_rfl⟩)
    have ll : L ≤ 1 / 2 :=
      (fold_bounds ((univ \ w).filter (fun j => g j = g a)) hr).2.2
    rw [change_diff u b (L := L) (H := H) (by linarith only [ll])
      (by linarith only [hh, (hr a).2]), min_eq_right (by linarith only [hh] :
        2 * H ≤ 2 * r a)]
    simp [Hit.bit, active, h]
  · have ll : r a ≤ L :=
      (le_fold_max _).mpr (Or.inr ⟨a, by simp [h], le_rfl⟩)
    have hzero : min (cell u).hi (min (2 * r a) (2 * H)) ≤ max (cell u).lo (2 * L) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans
        ((by linarith only [ll] : 2 * r a ≤ 2 * L).trans (le_max_right _ _)))
    rw [max_eq_left (sub_nonpos.mpr hzero)]
    simp [Hit.bit, active, h]

theorem fresh_loss (g : A → I) (r : A → ℝ) (a : A) (f : Finset A → ℝ)
    (u : I → Slot n) (b : I → Bool)
    (hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) (1 / 2)) (hf : ∀ w, f w ∈ Set.Icc (0 : ℝ) 1) :
    avg (fresh g r u b) (fun w => Hit.bit (active w a) * f w) =
      Hit.bit (b (g a)) * (2 * s g r a u * reply g r a f (u (g a)) b u) := by
  let i := g a
  let js := tests g i
  let G := wordPrimitive (doubled r) js (cost g r i f) b u
  let W := fun w => primitive (doubled r) js (matchWord w js)
  have expansion (x : ℝ) : G x = ∑ w, W w x * (f w * rest g r i w b u) :=
    expand_price js (doubled r) (fun w => matchWord w js)
      (fun w => f w * rest g r i w b u) x
  have expand : part G (2 * r a) (cell (u i)) =
      ∑ w, part (W w) (2 * r a) (cell (u i)) * (f w * rest g r i w b u) := by
    unfold part
    rw [expansion, expansion, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
  calc
    _ = Hit.bit (b i) * (part G (2 * r a) (cell (u i)) / (cell (u i)).width) := by
      rw [expand, div_eq_mul_inv, sum_mul, mul_sum]
      refine sum_congr rfl (fun w _ => ?_)
      rw [fresh_split g r u b w i]
      calc
        _ = (Hit.bit (active w a) * max 0 (change (b i) (u i) (hi g r w i) -
            change (b i) (u i) (lo g r (univ \ w) i))) * (f w * rest g r i w b u) := by ring
        _ = _ := by
          rw [own_part g r a w (b i) (u i) hr]
          unfold W js i
          ring
    _ = _ := by
      have hb : Bounded G := primitive_bounded _ _ _ (fun w => cost_bounded g r i f hf w b u)
      rw [part_eq_price hb (cell_proper (u i))]
      change _ = Hit.bit (b i) * (2 * (lengthBelow (2 * r a) (cell (u i)) /
        (2 * (cell (u i)).width)) * localPrice G (2 * r a) (cell (u i)))
      ring

lemma reply_away (g : A → I) (r : A → ℝ) (a : A) (f : Finset A → ℝ)
    (j : Slot n) (b c : I → Bool) (u v : I → Slot n)
    (bs : ∀ k, k ≠ g a → b k = c k) (us : ∀ k, k ≠ g a → u k = v k) :
    reply g r a f j b u = reply g r a f j c v := by
  have same (w : Finset A) : rest g r (g a) w b u = rest g r (g a) w c v := by
    refine prod_congr rfl (fun k _ => ?_)
    by_cases hk : k = g a
    · subst k
      simp [restFactor]
    rw [bs k hk, us k hk]
  have sameCost : (fun z => cost g r (g a) f z b u) =
      (fun z => cost g r (g a) f z c v) := by
    funext z
    simp only [cost, same]
  simp only [reply, blockPrice, wordPrimitive, sameCost]

theorem loss (g : A → I) (r : A → ℝ) (u : I → Slot n) (a : A) (f : Finset A → ℝ)
    (hr : ∀ j, r j ∈ Set.Icc (0 : ℝ) (1 / 2)) (hf : ∀ w, f w ∈ Set.Icc (0 : ℝ) 1) :
    avg (kernel g r u) (fun z => Hit.bit (active z.2 a) * f z.2) =
      s g r a u * t g r a f u := by
  rw [kernel, Hit.average_experiment]
  simp only [fresh_loss g r a f u _ hr hf]
  let i := g a
  let F := fun b => 2 * s g r a u * reply g r a f (u i) b u
  have eq : avg (fair I) (fun b => Hit.bit (b i) * F b) =
      avg (fair I) (fun b => Hit.bit (b i)) * avg (fair I) F := by
    rw [← iid_coin_eq_fair]
    exact Hit.erased_factor (fun _ : I => coin) i (fun b => Hit.bit (b i)) F
      (fun _ _ h => congrArg Hit.bit h) (fun b c h => by
        unfold F
        rw [reply_away g r a f (u i) b c u u h (fun _ _ => rfl)])
  rw [eq, sign_mean]
  unfold F
  rw [avg_mul]
  unfold t maskMean i
  ring

def gain (g : A → I) (r : A → ℝ) (a : A) (f : Finset A → ℝ) (bottom : Bool)
    (j : Slot n) (u : I → Slot n) :=
  let x := maskMean (reply g r a f j) u
  (1 - x) * Hit.target bottom x

theorem split_gain (n : ℕ) (g : A → I) (r : A → ℝ) (a : A) (f : Finset A → ℝ)
    (bottom : Bool) (a0 : 0 < 2 * r a) (a1 : 2 * r a ≤ 1) :
    avg (base I n) (fun u =>
      s g r a u * (Hit.gate (s g r a u) (t g r a f u) * Hit.target bottom (t g r a f u))) =
    r a * overlap a0 a1 (fun j : Slot n =>
      avg (base I n) (gain g r a f bottom j)) := by
  let S := fun j : Slot n => chance (2 * r a) (cell j)
  let F := fun j (u : I → Slot n) => S j * (S j * gain g r a f bottom j u)
  have away (j : Slot n) (u v : I → Slot n) (h : ∀ k, k ≠ g a → u k = v k) : F j u = F j v := by
    have he : maskMean (reply g r a f j) u = maskMean (reply g r a f j) v :=
      congrArg (avg (fair I))
        (funext fun b => reply_away g r a f j b b u v (fun _ _ => rfl) h)
    simp only [F, gain, he]
  calc
    _ = avg (base I n) (fun u => F (u (g a)) u) := by
      refine congrArg (avg (base I n)) (funext fun u => ?_)
      unfold F S s t gain Hit.gate
      ring
    _ = avg (Block.prior n) (fun j => avg (base I n) (F j)) :=
      split_coordinate _ (g a) F away
    _ = _ := by
      unfold F
      simp only [avg_mul]
      rw [overlap]
      simp only [avg, mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      simp only [posterior, S]
      have hp : 0 < r a := by linarith only [a0]
      field_simp

variable [DecidableEq X]
variable {E : A → Finset X} {p π : A → ℝ} {c : X → ℝ} {D : ℝ}
  {z : Profile A X (Finset A)}

theorem fixed_overlap (g : A → I) (lower : ∀ a, 0 < D * π a)
    (width : ∀ a, D * π a < 1 / 4)
    (fixed : update E active p π c D (1 / 8) (fun r w => prob g r w) z = z)
    (a : A) (keep : z.1 a ≠ 1 / 4) (deep : radius (2 * n) < 2 * z.1 a) :
    let f := fun w => rejection E (z.2 w) a
    let bottom := decide (z.1 a = D * π a)
    z.1 a / 8192 ≤ avg (base I n) (fun u =>
      s g z.1 a u * (Hit.gate (s g z.1 a u) (t g z.1 a f u) *
        Hit.target bottom (t g z.1 a f u))) := by
  let f := fun w => rejection E (z.2 w) a
  let bottom := decide (z.1 a = D * π a)
  obtain ⟨prices, rates⟩ := simultaneous width fixed
  have hr (j : A) : z.1 j ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    obtain ⟨lo, hi, _⟩ := rate_cases (width j) (rates j)
    exact ⟨(lower j).le.trans lo, hi.trans (by norm_num)⟩
  have hf (w) : f w ∈ Set.Icc (0 : ℝ) 1 := (prices w).rejection_range a
  obtain ⟨lo, hi, atBottom, interior, _⟩ := rate_cases (width a) (rates a)
  have hp := (lower a).trans_le lo
  have a0 : 0 < 2 * z.1 a := by linarith only [hp]
  have a1 : 2 * z.1 a ≤ 1 := by linarith only [hi]
  have mean := conditional_price n g z.1 a f hr hf a0 a1
  have pos : 1 / 8192 ≤ overlap a0 a1 (fun j : Slot n =>
      avg (base I n) (fun u => gain g z.1 a f bottom j u)) := by
    by_cases low : z.1 a = D * π a
    · have aux := word_bottom a0 a1 deep (fun _ : I => Block.prior n)
        (doubled z.1) (tests g (g a)) (cost g z.1 (g a) f)
        (cost_bounded g z.1 (g a) f hf) (mean.le.trans (atBottom low))
      simp only [gain, bottom, decide_eq_true low, Hit.target, if_true, mul_one]
      exact aux
    · have aux := word_overlap a0 a1 deep (fun _ : I => Block.prior n)
        (doubled z.1) (tests g (g a)) (cost g z.1 (g a) f)
        (cost_respects n g z.1 (g a) f) (cost_bounded g z.1 (g a) f hf)
        (mean.trans (interior (lt_of_le_of_ne lo (Ne.symm low)) (lt_of_le_of_ne hi keep)))
      simp only [gain, bottom, decide_eq_false low, Hit.target, Bool.false_eq_true, if_false,
        show ∀ x : ℝ, (1 - x) * x = x * (1 - x) from fun _ => mul_comm _ _]
      exact aux
  dsimp only
  rw [split_gain n g z.1 a f bottom a0 a1]
  exact (show z.1 a / 8192 = z.1 a * (1 / 8192) by ring).trans_le
    (mul_le_mul_of_nonneg_left pos hp.le)

theorem fixed_gain (g : A → I) (lower : ∀ a, 0 < D * π a)
    (width : ∀ a, D * π a < 1 / 4)
    (fixed : update E active p π c D (1 / 8) (fun r w => prob g r w) z = z)
    (a : A) (keep : z.1 a ≠ 1 / 4) (deep : radius (2 * n) < 2 * z.1 a) :
    let f := fun w => rejection E (z.2 w) a
    let bottom := decide (z.1 a = D * π a)
    z.1 a / 8192 ≤ avg (full n g z.1) (fun x =>
      Hit.bit (active x.2.2 a) * (Hit.gate (s g z.1 a x.1) (t g z.1 a f x.1) *
        Hit.target bottom (f x.2.2))) := by
  let f := fun w => rejection E (z.2 w) a
  obtain ⟨prices, rates⟩ := simultaneous width fixed
  have hr (j : A) : z.1 j ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    obtain ⟨lo, hi, _⟩ := rate_cases (width j) (rates j)
    exact ⟨(lower j).le.trans lo, hi.trans (by norm_num)⟩
  have hf (w) : f w ∈ Set.Icc (0 : ℝ) 1 := (prices w).rejection_range a
  exact Hit.block_gain (base I n) (kernel g z.1) (fun x => active x.2.2 a)
    (fun x => f x.2.2) (decide (z.1 a = D * π a))
    (s := s g z.1 a) (t := t g z.1 a f)
    (fun u => activation g z.1 u a (hr a)) (fun u => loss g z.1 u a f hr hf)
    (fixed_overlap g lower width fixed a keep deep)

end SampleCompression.ModeBlock
end
