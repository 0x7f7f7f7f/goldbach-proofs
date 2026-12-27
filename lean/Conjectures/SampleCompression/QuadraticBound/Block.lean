import Conjectures.SampleCompression.QuadraticBound.Contraction

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Block

open SampleCompression.Score SampleCompression.Contraction

structure Band where
  lo : ℝ
  hi : ℝ

def Band.Proper (b : Band) : Prop := 0 ≤ b.lo ∧ b.lo < b.hi ∧ b.hi ≤ 1

def radius (k : ℕ) : ℝ := (1 / 32 : ℝ) ^ k

def regular (k : ℕ) : Band := ⟨radius (k + 2), radius k⟩

def chain (k : ℕ) : ℕ → List Band
  | 0 => [⟨0, radius k⟩]
  | n + 1 => regular k :: chain (k + 2) n

def blocks (n : ℕ) : List Band :=
  chain 0 n ++ (⟨radius 1, 1⟩ :: chain 1 n)

theorem radius_pos (k : ℕ) : 0 < radius k := by
  unfold radius
  positivity

theorem radius_le_one (k : ℕ) : radius k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem radius_succ (k : ℕ) : radius (k + 1) = radius k / 32 := by
  rw [radius, radius, pow_succ]
  ring

theorem regular_proper (k : ℕ) : (regular k).Proper := by
  refine ⟨(radius_pos _).le, ?_, radius_le_one _⟩
  change radius (k + 1 + 1) < radius k
  rw [radius_succ, radius_succ]
  linarith only [radius_pos k]

private theorem chain_proper {k n : ℕ} {b : Band} (hb : b ∈ chain k n) : b.Proper := by
  induction n generalizing k with
  | zero =>
    simp only [chain, List.mem_singleton] at hb
    subst b
    exact ⟨le_rfl, radius_pos _, radius_le_one _⟩
  | succ n ih =>
    rw [chain, List.mem_cons] at hb
    rcases hb with rfl | h
    · exact regular_proper k
    · exact ih h

theorem blocks_proper {n : ℕ} {b : Band} (hb : b ∈ blocks n) : b.Proper := by
  rw [blocks, List.mem_append, List.mem_cons] at hb
  rcases hb with h | rfl | h
  · exact chain_proper h
  · exact ⟨(radius_pos _).le, by norm_num [radius], le_rfl⟩
  · exact chain_proper h

private theorem chain_mem (k j n : ℕ) (hj : j < n) :
    regular (k + 2 * j) ∈ chain k n := by
  induction j generalizing k n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simp [chain]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [chain, show k + 2 * (j + 1) = k + 2 + 2 * j by omega]
      exact List.mem_cons_of_mem _ (ih _ _ (by omega))

theorem regular_mem {k n : ℕ} (hk : k < 2 * n) : regular k ∈ blocks n := by
  rw [blocks, List.mem_append, List.mem_cons]
  have h : k = 0 + 2 * (k / 2) ∨ k = 1 + 2 * (k / 2) := by omega
  rcases h with h | h
  · exact Or.inl (h.symm ▸ chain_mem 0 (k / 2) n (by omega))
  · exact Or.inr (Or.inr (h.symm ▸ chain_mem 1 (k / 2) n (by omega)))

theorem telescope (n : ℕ) (g : ℝ → ℝ) :
    ((blocks n).map (fun b => g b.hi - g b.lo)).sum = 2 * (g 1 - g 0) := by
  have one (j k : ℕ) :
      ((chain k j).map (fun b => g b.hi - g b.lo)).sum = g (radius k) - g 0 := by
    induction j generalizing k with
    | zero => simp [chain]
    | succ j ih =>
      rw [chain, List.map_cons, List.sum_cons, ih]
      simp only [regular]
      ring
  rw [blocks, List.map_append, List.sum_append, one, List.map_cons, List.sum_cons, one]
  rw [show radius 0 = 1 by simp [radius]]
  ring

theorem common_depth {I : Type*} [Fintype I] [Nonempty I] (γ : I → ℝ) (pos : ∀ i, 0 < γ i) :
    ∃ n : ℕ, ∀ i, radius (2 * n) < γ i / 32 ^ 2 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ γ Finset.univ_nonempty
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (pos i) (by norm_num : (0 : ℝ) < 32 ^ 2)) (by norm_num : (1 / 32 : ℝ) < 1)
  refine ⟨n, fun j => ?_⟩
  have h : radius (2 * n) ≤ radius n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  exact (h.trans_lt hn).trans_le
    (div_le_div_of_nonneg_right (hi j (Finset.mem_univ _)) (by norm_num))

structure Good (α : ℝ) (b : Band) : Prop where
  proper : b.Proper
  top : α ≤ b.hi
  near : b.hi ≤ 32 * α
  low : 32 * b.lo ≤ α

private theorem bracket {m : ℕ} {α : ℝ} (ha : α ≤ 1) (hm : radius m < α) :
    ∃ k < m, radius (k + 1) < α ∧ α ≤ radius k := by
  induction m with
  | zero =>
    simp [radius] at hm
    exact False.elim (ha.not_gt hm)
  | succ m ih =>
    rcases lt_or_ge (radius m) α with h | h
    · obtain ⟨k, hk, low, high⟩ := ih h
      exact ⟨k, by omega, low, high⟩
    · exact ⟨m, Nat.lt_succ_self m, hm, h⟩

theorem exists_good {n : ℕ} {α : ℝ} (ha : α ≤ 1) (hn : radius (2 * n) < α) :
    ∃ b ∈ blocks n, Good α b := by
  obtain ⟨k, hk, low, high⟩ := bracket ha hn
  refine ⟨regular k, regular_mem hk, regular_proper k, high, ?_, ?_⟩
  · change radius k ≤ 32 * α
    rw [radius_succ] at low
    linarith only [low]
  · change 32 * radius (k + 1 + 1) ≤ α
    rw [radius_succ]
    linarith only [low]

def Bounded (G : ℝ → ℝ) : Prop :=
  ∀ x y, x ≤ y → 0 ≤ G y - G x ∧ G y - G x ≤ y - x

def primitive {J : Type*} (r : J → ℝ) : List J → (List Bool → ℝ) → ℝ → ℝ
  | [], price, x => price [] * x
  | j :: js, price, x =>
    primitive r js (fun w => price (true :: w)) (min x (r j)) +
    primitive r js (fun w => price (false :: w)) (max x (r j))

theorem primitive_bounded {J : Type*} (r : J → ℝ) (js : List J)
    (price : List Bool → ℝ) (hp : ∀ w, price w ∈ Set.Icc (0 : ℝ) 1) :
    Bounded (primitive r js price) := by
  induction js generalizing price with
  | nil =>
    intro x y hxy
    rw [primitive, primitive, ← mul_sub]
    exact ⟨mul_nonneg (hp []).1 (sub_nonneg.mpr hxy),
      mul_le_of_le_one_left (sub_nonneg.mpr hxy) (hp []).2⟩
  | cons j js ih =>
    intro x y hxy
    obtain ⟨lx, ux⟩ := ih (fun w => price (true :: w)) (fun w => hp _)
      _ _ (min_le_min_right (r j) hxy)
    obtain ⟨ly, uy⟩ := ih (fun w => price (false :: w)) (fun w => hp _)
      _ _ (max_le_max_right (r j) hxy)
    rw [primitive, primitive]
    constructor
    · linarith only [lx, ly]
    · linarith only [ux, uy, min_add_max x (r j), min_add_max y (r j)]

theorem primitive_piece {J : Type*} (r : J → ℝ) (js : List J)
    (price : List Bool → ℝ) {x y : ℝ} (hxy : x < y)
    (clean : ∀ j ∈ js, r j ≤ x ∨ y ≤ r j) :
    primitive r js price y - primitive r js price x =
      price (js.map (fun j => decide (y ≤ r j))) * (y - x) := by
  induction js generalizing price with
  | nil => simp [primitive, mul_sub]
  | cons j js ih =>
    have rest := fun k (hk : k ∈ js) => clean k (List.mem_cons_of_mem j hk)
    rw [primitive, primitive, List.map_cons]
    rcases clean j List.mem_cons_self with h | h
    · have hy : r j < y := h.trans_lt hxy
      rw [min_eq_right hy.le, min_eq_right h, max_eq_left hy.le, max_eq_left h,
        decide_eq_false (not_le.mpr hy), add_sub_add_left_eq_sub]
      exact ih (fun w => price (false :: w)) rest
    · have hx := hxy.le.trans h
      rw [min_eq_left h, min_eq_left hx, max_eq_right h, max_eq_right hx,
        decide_eq_true h, add_sub_add_right_eq_sub]
      exact ih (fun w => price (true :: w)) rest

theorem primitive_continuous {J P : Type*} [TopologicalSpace P] (js : List J)
    (r : P → J → ℝ) (price : P → List Bool → ℝ) (x : P → ℝ)
    (hr : ∀ j, Continuous (fun p => r p j))
    (hp : ∀ w, Continuous (fun p => price p w)) (hx : Continuous x) :
    Continuous (fun p => primitive (r p) js (price p) (x p)) := by
  induction js generalizing price x with
  | nil => exact (hp []).mul hx
  | cons j js ih =>
    exact (ih (fun p w => price p (true :: w)) _ (fun w => hp _) (hx.min (hr j))).add
      (ih (fun p w => price p (false :: w)) _ (fun w => hp _) (hx.max (hr j)))

abbrev Slot (n : ℕ) := Fin (blocks n).length

def cell {n : ℕ} (i : Slot n) : Band := (blocks n).get i

theorem cell_proper {n : ℕ} (i : Slot n) : (cell i).Proper :=
  blocks_proper ((blocks n).get_mem i)

theorem sum_half (n : ℕ) (G : ℝ → ℝ) :
    ∑ i : Slot n, (G (cell i).hi - G (cell i).lo) / 2 = G 1 - G 0 := by
  have h := telescope n G
  let f := fun b : Band => G b.hi - G b.lo
  have eq : ((blocks n).map f).sum = ∑ i : Slot n, f (cell i) := by
    conv_lhs => rw [← (blocks n).ofFn_get, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [show ((blocks n).map (fun b => G b.hi - G b.lo)).sum = _ from eq] at h
  simp only [f, div_eq_mul_inv, ← Finset.sum_mul] at h ⊢
  linarith only [h]

def Band.width (b : Band) : ℝ := b.hi - b.lo

theorem Band.Proper.width_pos {b : Band} (h : b.Proper) : 0 < b.width :=
  sub_pos.mpr h.2.1

def prior (n : ℕ) : Law (Slot n) where
  prob i := (cell i).width / 2
  nonneg i := (div_pos (cell_proper i).width_pos (by norm_num : (0 : ℝ) < 2)).le
  total := by simpa only [Band.width, id_eq, sub_zero] using sum_half n id

def part (G : ℝ → ℝ) (α : ℝ) (b : Band) :=
  G (min b.hi α) - G (min b.lo α)

def lengthBelow (α : ℝ) (b : Band) := part id α b

def chance (α : ℝ) (b : Band) := lengthBelow α b / (2 * b.width)

theorem length_bounds {b : Band} (h : b.Proper) (α : ℝ) :
    0 ≤ lengthBelow α b ∧ lengthBelow α b ≤ b.width := by
  change 0 ≤ min b.hi α - min b.lo α ∧ min b.hi α - min b.lo α ≤ b.hi - b.lo
  refine ⟨sub_nonneg.mpr (min_le_min_right α h.2.1.le), ?_⟩
  linarith only [min_add_max b.hi α, min_add_max b.lo α, max_le_max_right α h.2.1.le]

theorem chance_bounds {b : Band} (h : b.Proper) (α : ℝ) :
    0 ≤ chance α b ∧ chance α b ≤ 1 / 2 := by
  have w := h.width_pos
  unfold chance
  refine ⟨div_nonneg (length_bounds h α).1 (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith only [(length_bounds h α).2]

theorem sum_part (n : ℕ) (G : ℝ → ℝ) {α : ℝ} (a0 : 0 ≤ α) (a1 : α ≤ 1) :
    ∑ i : Slot n, part G α (cell i) / 2 = G α - G 0 := by
  simpa only [part, min_eq_right a1, min_eq_left a0] using
    sum_half n (fun x => G (min x α))

theorem activation (n : ℕ) {α : ℝ} (a0 : 0 ≤ α) (a1 : α ≤ 1) :
    avg (prior n) (fun i => chance α (cell i)) = α / 2 := by
  have aux (i : Slot n) :
      (prior n).prob i * chance α (cell i) = (part id α (cell i) / 2) * (1 / 2) := by
    have w := (cell_proper i).width_pos
    simp only [prior, chance, lengthBelow]
    field_simp
  rw [avg]
  simp only [aux, ← Finset.sum_mul, sum_part n id a0 a1, id_eq, sub_zero]
  ring

def posterior (n : ℕ) {α : ℝ} (a0 : 0 < α) (a1 : α ≤ 1) : Law (Slot n) where
  prob i := (prior n).prob i * chance α (cell i) / (α / 2)
  nonneg i := div_nonneg (mul_nonneg ((prior n).nonneg i)
      (chance_bounds (cell_proper i) α).1) (by positivity)
  total := by
    have h := activation n a0.le a1
    rw [avg] at h
    simp only [div_eq_mul_inv, ← Finset.sum_mul] at h ⊢
    rw [h, mul_inv_cancel₀ (by positivity)]

def localPrice (G : ℝ → ℝ) (α : ℝ) (b : Band) :=
  part G α b / lengthBelow α b

def meanPrice (G : ℝ → ℝ) (α : ℝ) := (G α - G 0) / α

theorem part_bounds {G : ℝ → ℝ} (hg : Bounded G) {b : Band} (h : b.Proper) (α : ℝ) :
    0 ≤ part G α b ∧ part G α b ≤ lengthBelow α b :=
  hg _ _ (min_le_min_right α h.2.1.le)

theorem localPrice_bounds {G : ℝ → ℝ} (hg : Bounded G) {b : Band} (h : b.Proper) (α : ℝ) :
    localPrice G α b ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨lo, hi⟩ := part_bounds hg h α
  unfold localPrice
  refine ⟨div_nonneg lo (length_bounds h α).1, ?_⟩
  rcases (length_bounds h α).1.eq_or_lt with z | p
  · simp [← z]
  · exact (div_le_one p).mpr hi

theorem part_eq_price {G : ℝ → ℝ} (hg : Bounded G) {b : Band} (h : b.Proper) (α : ℝ) :
    part G α b = lengthBelow α b * localPrice G α b := by
  rcases (length_bounds h α).1.eq_or_lt with z | p
  · obtain ⟨lo, hi⟩ := part_bounds hg h α
    rw [← z, zero_mul]
    linarith only [z, lo, hi]
  · rw [localPrice, mul_div_cancel₀ _ p.ne']

theorem posterior_prob {n : ℕ} {α : ℝ} (a0 : 0 < α) (a1 : α ≤ 1) (i : Slot n) :
    (posterior n a0 a1).prob i = lengthBelow α (cell i) / (2 * α) := by
  have w := (cell_proper i).width_pos
  simp only [posterior, prior, chance]
  field_simp

theorem posterior_mean {G : ℝ → ℝ} (hg : Bounded G) (n : ℕ) {α : ℝ}
    (a0 : 0 < α) (a1 : α ≤ 1) :
    avg (posterior n a0 a1) (fun i => localPrice G α (cell i)) = meanPrice G α := by
  have aux (i : Slot n) :
      (posterior n a0 a1).prob i * localPrice G α (cell i) =
        (part G α (cell i) / 2) * α⁻¹ := by
    rw [posterior_prob, part_eq_price hg (cell_proper i)]
    ring
  rw [avg]
  simp only [aux, ← Finset.sum_mul]
  rw [sum_part n G a0.le a1, meanPrice, div_eq_mul_inv]

namespace Good

variable {α : ℝ} {b : Band}

theorem pos (h : Good α b) : 0 < α := by
  linarith only [h.proper.1, h.proper.2.1, h.near]

theorem below (h : Good α b) : b.lo < α := by
  linarith only [h.low, h.pos]

theorem portion (h : Good α b) : lengthBelow α b = α - b.lo := by
  simp only [lengthBelow, part, min_eq_right h.top, min_eq_left h.below.le, id_eq]

theorem posterior_lower {n : ℕ} {i : Slot n} (h : Good α (cell i))
    (a0 : 0 < α) (a1 : α ≤ 1) :
    31 / 64 ≤ (posterior n a0 a1).prob i := by
  rw [posterior_prob, h.portion, le_div_iff₀ (by positivity)]
  linarith only [h.low]

theorem chance_lower (h : Good α b) : 31 / 2048 ≤ chance α b := by
  have w := h.proper.width_pos
  rw [chance, h.portion, le_div_iff₀ (by positivity)]
  unfold Band.width
  linarith only [h.low, h.near, h.proper.1]

theorem price_difference (h : Good α b) {G : ℝ → ℝ} (hg : Bounded G) :
    |meanPrice G α - localPrice G α b| ≤ b.lo / α := by
  have part_id := part_eq_price hg h.proper α
  rw [h.portion, part, min_eq_right h.top, min_eq_left h.below.le] at part_id
  obtain ⟨lo, hi⟩ := hg _ _ h.proper.1
  obtain ⟨l, u⟩ := localPrice_bounds hg h.proper α
  have l' := mul_le_mul_of_nonneg_left l h.proper.1
  have u' := mul_le_mul_of_nonneg_left u h.proper.1
  apply (le_div_iff₀ h.pos).mpr
  rw [← abs_of_pos h.pos, ← abs_mul, abs_of_pos h.pos, sub_mul, meanPrice,
    div_mul_cancel₀ _ h.pos.ne']
  exact abs_le.mpr ⟨by linarith only [part_id, lo, l', u'], by linarith only [part_id, hi, l']⟩

theorem price_bound (h : Good α b) {G : ℝ → ℝ} (hg : Bounded G) :
    |meanPrice G α - localPrice G α b| ≤ 1 / 32 :=
  (h.price_difference hg).trans ((div_le_iff₀ h.pos).mpr (by linarith only [h.low]))

theorem interior (h : Good α b) {G : ℝ → ℝ} (hg : Bounded G)
    (target : meanPrice G α = 1 / 8) :
    3 / 32 ≤ localPrice G α b ∧ localPrice G α b ≤ 5 / 32 := by
  obtain ⟨l, u⟩ := abs_le.mp (h.price_bound hg)
  constructor <;> linarith only [l, u, target]

theorem bottom (h : Good α b) {G : ℝ → ℝ} (hg : Bounded G)
    (target : meanPrice G α ≤ 1 / 8) :
    localPrice G α b ≤ 5 / 32 := by
  linarith only [(abs_le.mp (h.price_bound hg)).1, target]

end Good

variable {n : ℕ} {α : ℝ}

theorem exists_good_slot (a1 : α ≤ 1) (deep : radius (2 * n) < α) :
    ∃ i : Slot n, Good α (cell i) := by
  obtain ⟨b, hb, good⟩ := exists_good a1 deep
  rw [← (blocks n).ofFn_get, List.mem_ofFn] at hb
  obtain ⟨i, rfl⟩ := hb
  exact ⟨i, good⟩

theorem uniform_geometry {I : Type*} [Fintype I] [Nonempty I] (γ : I → ℝ)
    (pos : ∀ i, 0 < γ i) :
    ∃ n : ℕ, ∀ i, ∀ r : ℝ, γ i ≤ 2 * r → r ≤ 1 / 4 →
      (avg (prior n) (fun j => chance (2 * r) (cell j)) = r) ∧
      ∃ j : Slot n, Good (2 * r) (cell j) := by
  obtain ⟨n, deep⟩ := common_depth γ pos
  refine ⟨n, fun i r lo hi => ?_⟩
  have a0 := (pos i).trans_le lo
  have a1 : 2 * r ≤ 1 := by linarith
  have hn : radius (2 * n) < 2 * r := by linarith only [deep i, lo, pos i]
  exact ⟨by rw [activation n a0.le a1]; ring, exists_good_slot a1 hn⟩

def overlap (a0 : 0 < α) (a1 : α ≤ 1) (gain : Slot n → ℝ) :=
  avg (posterior n a0 a1) (fun i => chance α (cell i) * gain i)

theorem overlap_lower (a0 : 0 < α) (a1 : α ≤ 1) (deep : radius (2 * n) < α)
    {gain : Slot n → ℝ} (pos : ∀ i, 0 ≤ gain i)
    (good : ∀ i, Good α (cell i) → 1 / 32 ≤ gain i) :
    1 / 8192 ≤ overlap a0 a1 gain := by
  obtain ⟨i, hi⟩ := exists_good_slot a1 deep
  let P := posterior n a0 a1
  have hp := hi.posterior_lower a0 a1
  have hc := hi.chance_lower
  have ci := (chance_bounds (cell_proper i) α).1
  have aux : (31 / 2048 : ℝ) * (1 / 32) ≤ chance α (cell i) * gain i :=
    mul_le_mul hc (good i hi) (by norm_num) ci
  calc
    (1 : ℝ) / 8192 ≤ 31 / 64 * (31 / 2048 * (1 / 32)) := by norm_num
    _ ≤ P.prob i * (chance α (cell i) * gain i) :=
      mul_le_mul hp aux (by norm_num) (P.nonneg i)
    _ ≤ _ := by
      unfold overlap avg
      exact Finset.single_le_sum
        (f := fun j => P.prob j * (chance α (cell j) * gain j))
        (fun j _ => mul_nonneg (P.nonneg j)
          (mul_nonneg (chance_bounds (cell_proper j) α).1 (pos j))) (Finset.mem_univ i)

theorem bottom_overlap {G : ℝ → ℝ} (hg : Bounded G) (a0 : 0 < α)
    (a1 : α ≤ 1) (deep : radius (2 * n) < α)
    (target : meanPrice G α ≤ 1 / 8) :
    1 / 8192 ≤ overlap a0 a1 (fun i : Slot n => 1 - localPrice G α (cell i)) := by
  apply overlap_lower a0 a1 deep
  · intro i
    exact sub_nonneg.mpr (localPrice_bounds hg (cell_proper i) α).2
  · intro i h
    linarith only [h.bottom hg target]

theorem interior_overlap {G : ℝ → ℝ} (hg : Bounded G) (a0 : 0 < α)
    (a1 : α ≤ 1) (deep : radius (2 * n) < α) (target : meanPrice G α = 1 / 8)
    {gain : Slot n → ℝ} (pos : ∀ i, 0 ≤ gain i)
    (spread : ∀ i, Good α (cell i) →
      localPrice G α (cell i) * (1 - localPrice G α (cell i)) / 2 ≤ gain i) :
    1 / 8192 ≤ overlap a0 a1 gain := by
  apply overlap_lower a0 a1 deep pos
  intro i h
  obtain ⟨lo, hi⟩ := h.interior hg target
  have aux := mul_le_mul lo (show 27 / 32 ≤ 1 - localPrice G α (cell i) by linarith)
    (by norm_num) (localPrice_bounds hg (cell_proper i) α).1
  linarith only [aux, spread i h]

section OtherIndices

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*} [∀ i, Fintype (A i)]

theorem product_overlap {G : ℝ → ℝ} (hg : Bounded G) (a0 : 0 < α)
    (a1 : α ≤ 1) (deep : radius (2 * n) < α) (target : meanPrice G α = 1 / 8)
    (p : ∀ i, Law (A i)) (F : Slot n → (I → Bool) → (∀ i, A i) → ℝ)
    (respects : ∀ j, RespectsMask (F j))
    (bounded : ∀ j b u, F j b u ∈ Set.Icc (0 : ℝ) 1)
    (identified : ∀ j, 0 < lengthBelow α (cell j) →
      avg (productLaw p) (maskMean (F j)) = localPrice G α (cell j)) :
    1 / 8192 ≤ overlap a0 a1 (fun j =>
      avg (productLaw p) (fun u => maskMean (F j) u * (1 - maskMean (F j) u))) := by
  apply interior_overlap hg a0 a1 deep target
  · intro j
    apply le_avg
    intro u
    have low : 0 ≤ maskMean (F j) u := le_avg (fair I) (fun b => (bounded j b u).1)
    have high : maskMean (F j) u ≤ 1 := avg_le (fair I) (fun b => (bounded j b u).2)
    exact mul_nonneg low (sub_nonneg.mpr high)
  · intro j h
    have hp : 0 < lengthBelow α (cell j) := by
      rw [h.portion]
      exact sub_pos.mpr h.below
    rw [← identified j hp]
    exact product_erasure p (F j) (respects j) (bounded j)

private theorem bounded_avg {U : Type*} [Fintype U] (ν : Law U) (G : U → ℝ → ℝ)
    (h : ∀ u, Bounded (G u)) :
    Bounded (fun x => avg ν (fun u => G u x)) := by
  intro x y hxy
  rw [← avg_sub]
  exact ⟨le_avg ν (fun u => (h u x y hxy).1), avg_le ν (fun u => (h u x y hxy).2)⟩

private theorem localPrice_avg {U : Type*} [Fintype U] (ν : Law U) (G : U → ℝ → ℝ)
    (α : ℝ) (b : Band) :
    localPrice (fun x => avg ν (fun u => G u x)) α b =
      avg ν (fun u => localPrice (G u) α b) := by
  simp only [localPrice, part, ← avg_sub]
  simp only [div_eq_inv_mul, avg_mul]

variable {J : Type*}

def wordPrimitive (r : J → ℝ) (js : List J)
    (cost : List Bool → (I → Bool) → (∀ i, A i) → ℝ)
    (b : I → Bool) (u : ∀ i, A i) : ℝ → ℝ :=
  primitive r js (fun w => cost w b u)

def averagedPrice (p : ∀ i, Law (A i)) (r : J → ℝ) (js : List J)
    (cost : List Bool → (I → Bool) → (∀ i, A i) → ℝ) (x : ℝ) :=
  avg (productLaw p) (fun u => avg (fair I) (fun b => wordPrimitive r js cost b u x))

def blockPrice (r : J → ℝ) (js : List J)
    (cost : List Bool → (I → Bool) → (∀ i, A i) → ℝ)
    (α : ℝ) (j : Slot n) (b : I → Bool) (u : ∀ i, A i) :=
  localPrice (wordPrimitive r js cost b u) α (cell j)

theorem averagedPrice_bounded (p : ∀ i, Law (A i)) (r : J → ℝ) (js : List J)
    (cost : List Bool → (I → Bool) → (∀ i, A i) → ℝ)
    (hc : ∀ w b u, cost w b u ∈ Set.Icc (0 : ℝ) 1) :
    Bounded (averagedPrice p r js cost) := by
  exact bounded_avg (productLaw p)
    (fun u x => avg (fair I) (fun b => wordPrimitive r js cost b u x))
    (fun u => bounded_avg _ (fun b => wordPrimitive r js cost b u)
      (fun b => primitive_bounded r js _ (fun w => hc w b u)))

theorem blockPrice_mean (p : ∀ i, Law (A i)) (r : J → ℝ) (js : List J)
    (cost : List Bool → (I → Bool) → (∀ i, A i) → ℝ) (α : ℝ) (j : Slot n) :
    avg (productLaw p) (maskMean (blockPrice r js cost α j)) =
      localPrice (averagedPrice p r js cost) α (cell j) := by
  let g := fun (u : ∀ i, A i) (x : ℝ) =>
    avg (fair I) (fun b => wordPrimitive r js cost b u x)
  unfold averagedPrice
  rw [localPrice_avg (productLaw p) g]
  apply congrArg (avg (productLaw p))
  funext u
  exact (localPrice_avg (fair I) (fun b => wordPrimitive r js cost b u) α (cell j)).symm

theorem word_overlap (a0 : 0 < α) (a1 : α ≤ 1) (deep : radius (2 * n) < α)
    (p : ∀ i, Law (A i)) (r : J → ℝ) (js : List J)
    (cost : List Bool → (I → Bool) → (∀ i, A i) → ℝ)
    (dep : ∀ w, RespectsMask (cost w)) (hc : ∀ w b u, cost w b u ∈ Set.Icc (0 : ℝ) 1)
    (target : avg (posterior n a0 a1) (fun j =>
      avg (productLaw p) (maskMean (blockPrice r js cost α j))) = 1 / 8) :
    let t := fun j : Slot n => maskMean (blockPrice r js cost α j)
    1 / 8192 ≤ overlap a0 a1 (fun j =>
      avg (productLaw p) (fun u => t j u * (1 - t j u))) := by
  have hg := averagedPrice_bounded p r js cost hc
  simp only [blockPrice_mean, posterior_mean hg n a0 a1] at target
  refine product_overlap hg a0 a1 deep target p (blockPrice r js cost α) ?_ ?_
    (fun j _ => blockPrice_mean p r js cost α j)
  · intro j b u v eq
    have same : (fun w => cost w b u) = (fun w => cost w b v) :=
      funext fun w => dep w b u v eq
    simp only [blockPrice, wordPrimitive, same]
  · intro j b u
    exact localPrice_bounds (primitive_bounded r js _ (fun w => hc w b u)) (cell_proper j) α

theorem word_bottom (a0 : 0 < α) (a1 : α ≤ 1) (deep : radius (2 * n) < α)
    (p : ∀ i, Law (A i)) (r : J → ℝ) (js : List J)
    (cost : List Bool → (I → Bool) → (∀ i, A i) → ℝ)
    (hc : ∀ w b u, cost w b u ∈ Set.Icc (0 : ℝ) 1)
    (target : avg (posterior n a0 a1) (fun j =>
      avg (productLaw p) (maskMean (blockPrice r js cost α j))) ≤ 1 / 8) :
    1 / 8192 ≤ overlap a0 a1 (fun j : Slot n =>
      avg (productLaw p) (fun u => 1 - maskMean (blockPrice r js cost α j) u)) := by
  have hg := averagedPrice_bounded p r js cost hc
  simp only [blockPrice_mean, posterior_mean hg n a0 a1] at target
  simp only [avg_sub, avg_const, blockPrice_mean]
  exact bottom_overlap hg a0 a1 deep target

end OtherIndices

section Modes

variable {J Ω : Type*}

def trial (r : J → ℝ) (js : List J) (f : List Bool → ℝ) : ℝ :=
  (primitive r js f 1 - primitive r js f 0) / 2 + f (js.map fun _ => false) / 2

theorem trial_blocks (n : ℕ) (r : J → ℝ) (js : List J) (f : List Bool → ℝ) :
    avg (prior n) (fun i =>
      (primitive r js f (cell i).hi - primitive r js f (cell i).lo) / (2 * (cell i).width)
        + f (js.map fun _ => false) / 2) = trial r js f := by
  let G := primitive r js f
  have aux (i : Slot n) :
      (prior n).prob i * ((G (cell i).hi - G (cell i).lo) / (2 * (cell i).width)) =
      ((G (cell i).hi - G (cell i).lo) / 2) * (1 / 2) := by
    have w := (cell_proper i).width_pos
    simp only [prior]
    field_simp
  rw [avg_add, avg_const, avg, trial]
  congr 1
  rw [Finset.sum_congr rfl (fun i _ => aux i), ← Finset.sum_mul, sum_half]
  unfold G
  ring

private theorem primitive_const (r : J → ℝ) (js : List J) (z x y : ℝ) :
    primitive r js (fun _ => z) y - primitive r js (fun _ => z) x = z * (y - x) := by
  induction js generalizing x y with
  | nil => simp [primitive, mul_sub]
  | cons j js ih =>
    rw [primitive, primitive, add_sub_add_comm, ih, ih, ← mul_add]
    congr 1
    linarith only [min_add_max x (r j), min_add_max y (r j)]

theorem trial_const (r : J → ℝ) (js : List J) (z : ℝ) : trial r js (fun _ => z) = z := by
  rw [trial, primitive_const]
  ring

variable [Fintype Ω] [DecidableEq Ω]

def modeMass (r : J → ℝ) (js : List J) (name : List Bool → Ω) (ω : Ω) : ℝ :=
  trial r js (fun w => if name w = ω then 1 else 0)

omit [Fintype Ω] in
theorem modeMass_nonnegative (r : J → ℝ) (js : List J) (name : List Bool → Ω) (ω : Ω) :
    0 ≤ modeMass r js name ω := by
  have h := primitive_bounded r js (fun w => if name w = ω then 1 else 0)
    (fun _ => by split <;> simp) 0 1 zero_le_one
  unfold modeMass trial
  exact add_nonneg (div_nonneg h.1 (by norm_num)) (by dsimp only; split <;> norm_num)

omit [Fintype Ω] in
theorem modeMass_continuous {P : Type*} [TopologicalSpace P] (js : List J)
    (r : P → J → ℝ) (name : List Bool → Ω) (ω : Ω)
    (hr : ∀ j, Continuous (fun p => r p j)) :
    Continuous (fun p => modeMass (r p) js name ω) := by
  have prim (x : ℝ) := primitive_continuous js r
    (fun _ w => if name w = ω then 1 else 0) (fun _ => x) hr (fun _ => continuous_const)
    continuous_const
  exact (((prim 1).sub (prim 0)).div_const _).add continuous_const

theorem mode_average (r : J → ℝ) (js : List J) (name : List Bool → Ω) (f : Ω → ℝ) :
    ∑ ω, modeMass r js name ω * f ω = trial r js (fun w => f (name w)) := by
  have aux (x : ℝ) :
      ∑ ω, primitive r js (fun w => if name w = ω then 1 else 0) x * f ω =
        primitive r js (fun w => f (name w)) x := by
    induction js generalizing name x with
    | nil => simp [primitive, mul_comm]
    | cons j js ih =>
      simp only [primitive, add_mul, Finset.sum_add_distrib]
      rw [ih (fun w => name (true :: w)), ih (fun w => name (false :: w))]
  have erased : ∑ ω, (if name (js.map fun _ => false) = ω then 1 else (0 : ℝ)) * f ω =
      f (name (js.map fun _ => false)) := by simp
  simp only [modeMass, trial, add_mul, Finset.sum_add_distrib]
  simp_rw [div_mul_eq_mul_div, sub_mul, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, aux, aux, erased]

def modeLaw (r : J → ℝ) (js : List J) (name : List Bool → Ω) : Law Ω where
  prob := modeMass r js name
  nonneg := modeMass_nonnegative r js name
  total := by simpa only [mul_one, trial_const] using mode_average r js name (fun _ => 1)

private theorem min_pair (x y z : ℝ) :
    min (min x y) z + min (max x y) z = min x z + min y z := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

private theorem probe {J : Type*} (r : J → ℝ) (j : J) (ls rs : List J) (f : List Bool → ℝ)
    (hf : ∀ w : List Bool, w.length = ls.length →
      ∀ b v, f (w ++ b :: v) = if b then 1 else 0)
    (x y : ℝ) :
    primitive r (ls ++ j :: rs) f y - primitive r (ls ++ j :: rs) f x =
      min y (r j) - min x (r j) := by
  induction ls generalizing f x y with
  | nil =>
    have ht : (fun w => f (true :: w)) = fun _ => (1 : ℝ) :=
      funext (fun w => hf [] rfl true w)
    have hn : (fun w => f (false :: w)) = fun _ => (0 : ℝ) :=
      funext (fun w => hf [] rfl false w)
    rw [List.nil_append, primitive, primitive, ht, hn, add_sub_add_comm,
      primitive_const, primitive_const]
    ring
  | cons k ls ih =>
    have ih' (v : Bool) := ih (fun w => f (v :: w))
      (fun w h b z => hf (v :: w) (by simp [h]) b z)
    rw [List.cons_append, primitive, primitive, add_sub_add_comm, ih' true, ih' false]
    linarith only [min_pair x (r k) (r j), min_pair y (r k) (r j)]

theorem mode_marginal (r : J → ℝ) (j : J) (ls rs : List J)
    (name : List Bool → Ω) (on : Ω → Bool)
    (bit : ∀ w : List Bool, w.length = ls.length → ∀ b v, on (name (w ++ b :: v)) = b)
    (lo : 0 ≤ r j) (hi : r j ≤ 1) :
    (∑ ω, if on ω then modeMass r (ls ++ j :: rs) name ω else 0) = r j / 2 := by
  let f (ω : Ω) := if on ω then (1 : ℝ) else 0
  have hf (w : List Bool) (h : w.length = ls.length) (b : Bool) (v : List Bool) :
      f (name (w ++ b :: v)) = if b then 1 else 0 := by simp [f, bit w h]
  have h0 : f (name ((ls ++ j :: rs).map (fun _ => false))) = 0 := by
    rw [List.map_append, List.map_cons, hf _ (List.length_map ..)]
    rfl
  calc
    _ = ∑ ω, modeMass r (ls ++ j :: rs) name ω * f ω := by
      apply Finset.sum_congr rfl
      intro ω _
      unfold f
      split <;> simp
    _ = _ := by
      rw [mode_average, trial, probe r j ls rs _ hf, h0, min_eq_right hi, min_eq_left lo]
      ring

end Modes

end SampleCompression.Block
end
