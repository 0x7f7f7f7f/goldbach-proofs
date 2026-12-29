import Mathlib

/-!
# Rotation counts on translated half-open intervals

Integer lifts are counted separately, even for windows wider than one.
A reduced rational approximation controls a complete block by an integer
grid. Both the contracted and the expanded windows use the same map.
-/

open Finset
namespace UVGrid

/-- All integer translates placing the point in the given window. -/
noncomputable def lifts (x a b : ℝ) : Finset ℤ := Ioc ⌊x - b⌋ ⌊x - a⌋

theorem mem_lifts {x a b : ℝ} {m : ℤ} :
    m ∈ lifts x a b ↔ a ≤ x - m ∧ x - m < b := by
  rw [lifts, mem_Ioc, Int.floor_lt, Int.le_floor]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

/-- Pairs of a step index and a successful lift. -/
noncomputable def pairs (L : ℕ) (α ξ a b : ℝ) : Finset (Σ _ : ℕ, ℤ) :=
  (range L).sigma fun i => lifts (ξ + i * α) a b

theorem mem_pairs {L i : ℕ} {m : ℤ} {α ξ a b : ℝ} :
    (⟨i,m⟩ : Σ _ : ℕ, ℤ) ∈ pairs L α ξ a b ↔
      i < L ∧ a ≤ ξ + i * α - m ∧ ξ + i * α - m < b := by
  simp only [pairs, mem_sigma, mem_range, mem_lifts]

noncomputable def count (L : ℕ) (α ξ a b : ℝ) : ℝ := (pairs L α ξ a b).card

theorem count_eq_sum (L : ℕ) (α ξ a b : ℝ) :
    count L α ξ a b = ∑ i ∈ range L, ((lifts (ξ + i * α) a b).card : ℝ) := by
  rw [count, pairs, card_sigma, Nat.cast_sum]

variable {q : ℕ} {p : ℤ} {α a b : ℝ}

def grid (q : ℕ) (p : ℤ) (z : Σ _ : ℕ, ℤ) : ℤ := z.1 * p - q * z.2

theorem grid_inj (hq : 0 < q) (hp : Int.gcd p q = 1) (α ξ a b : ℝ) :
    Set.InjOn (grid q p) (pairs q α ξ a b) := by
  rintro ⟨i,m⟩ hi ⟨j,n⟩ hj e
  have ri := (mem_pairs.mp hi).1
  have rj := (mem_pairs.mp hj).1
  change (i : ℤ) * p - q * m = j * p - q * n at e
  have d : (q : ℤ) ∣ ((i : ℤ) - j) * p := ⟨m - n, by linear_combination e⟩
  have c : (j : ℤ) ≡ i [ZMOD (q : ℤ)] :=
    Int.modEq_of_dvd (Int.dvd_of_dvd_mul_left_of_gcd_one d (by rw [Int.gcd_comm, hp]))
  rw [Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at c
  have ij : i = j := by omega
  subst j
  have mn : m = n := mul_left_cancel₀ (by omega : (q : ℤ) ≠ 0) (by omega)
  subst n
  rfl

theorem grid_surj (hq : 0 < q) (hp : Int.gcd p q = 1) (z : ℤ) :
    ∃ i : ℕ, i < q ∧ ∃ m : ℤ, grid q p ⟨i,m⟩ = z := by
  have g := Int.gcd_eq_gcd_ab p q
  rw [hp, Nat.cast_one] at g
  let x := z * Int.gcdA p q
  have lo := Int.emod_nonneg x (by omega : (q : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < q)
  refine ⟨(x % q).toNat, by omega, -(x / q) * p - z * Int.gcdB p q, ?_⟩
  simp only [grid, Int.toNat_of_nonneg lo]
  have h := Int.emod_add_mul_ediv x q
  dsimp [x] at h ⊢
  linear_combination p * h - z * g

theorem grid_error (hq : 0 < q) {δ : ℝ} (hα : (q : ℝ)^2 * |α - (p : ℝ) / q| ≤ δ)
    {i : ℕ} (hi : i < q) (m : ℤ) :
    |(grid q p ⟨i,m⟩ : ℝ) - (q : ℝ) * ((i : ℝ) * α - m)| ≤ δ := by
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have e : (grid q p ⟨i,m⟩ : ℝ) - (q : ℝ) * ((i : ℝ) * α - m) =
      -((q : ℝ) * i * (α - (p : ℝ) / q)) := by
    simp only [grid]
    push_cast
    field_simp
    ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) * i)]
  calc
    _ ≤ ((q : ℝ) * q) * |α - (p : ℝ) / q| :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hi.le) pos.le) (abs_nonneg _)
    _ ≤ δ := by rw [← sq]; exact hα

theorem grid_lower (A B : ℝ) :
    B - A - 1 ≤ ((Ico ⌈A⌉ ⌈B⌉).card : ℝ) := by
  have h : (⌈B⌉ : ℝ) - ⌈A⌉ ≤ ((Ico ⌈A⌉ ⌈B⌉).card : ℝ) := by
    have z : ⌈B⌉ - ⌈A⌉ ≤ ((Ico ⌈A⌉ ⌈B⌉).card : ℤ) := by rw [Int.card_Ico]; omega
    exact_mod_cast z
  linarith [Int.le_ceil B, Int.ceil_lt_add_one A]

theorem grid_upper {A B : ℝ} (h : A ≤ B) :
    ((Ico ⌈A⌉ ⌈B⌉).card : ℝ) ≤ B - A + 1 := by
  have e : ((Ico ⌈A⌉ ⌈B⌉).card : ℝ) = (⌈B⌉ : ℝ) - ⌈A⌉ := by
    exact_mod_cast Int.card_Ico_of_le _ _ (Int.ceil_le_ceil h)
  linarith [Int.le_ceil A, Int.ceil_lt_add_one B]

/-- Uniform discrepancy in a full period of a reduced rational approximant. -/
theorem block_bound (hq : 0 < q) (hp : Int.gcd p q = 1)
    {δ : ℝ} (hα : (q : ℝ)^2 * |α - (p : ℝ) / q| ≤ δ) (ξ : ℝ) (hab : a ≤ b) :
    |count q α ξ a b - (q : ℝ) * (b - a)| ≤ 1 + 2 * δ := by
  have hd : 0 ≤ δ := (by positivity : 0 ≤ (q : ℝ)^2 * |α - (p : ℝ) / q|).trans hα
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  let Y := (pairs q α ξ a b).image (grid q p)
  have eq : count q α ξ a b = (Y.card : ℝ) := by
    unfold count Y
    rw [card_image_of_injOn (grid_inj hq hp α ξ a b)]
  have lower : Ico ⌈(q : ℝ) * (a - ξ) + δ⌉ ⌈(q : ℝ) * (b - ξ) - δ⌉ ⊆ Y := by
    intro z hz
    rw [mem_Ico, Int.ceil_le, Int.lt_ceil] at hz
    obtain ⟨i, hi, m, rfl⟩ := grid_surj hq hp z
    obtain ⟨e, f⟩ := abs_le.mp (grid_error hq hα hi m)
    refine mem_image_of_mem _ (mem_pairs.mpr ⟨hi, ?_, ?_⟩)
    · apply (mul_le_mul_iff_right₀ pos).mp
      linarith only [hz.1, f]
    · apply (mul_lt_mul_iff_right₀ pos).mp
      linarith only [hz.2, e]
  have upper : Y ⊆ Ico ⌈(q : ℝ) * (a - ξ) - δ⌉ ⌈(q : ℝ) * (b - ξ) + δ⌉ := by
    intro z hz
    obtain ⟨⟨i,m⟩, h, rfl⟩ := mem_image.mp hz
    obtain ⟨hi, h1, h2⟩ := mem_pairs.mp h
    obtain ⟨e, f⟩ := abs_le.mp (grid_error hq hα hi m)
    rw [mem_Ico, Int.ceil_le, Int.lt_ceil]
    constructor
    · linarith only [e, mul_le_mul_of_nonneg_left h1 pos.le]
    · linarith only [f, mul_lt_mul_of_pos_left h2 pos]
  rw [eq, abs_le]
  constructor
  · have bound := (grid_lower _ _).trans (Nat.cast_le.mpr (card_le_card lower))
    linarith only [bound]
  · have h : (q : ℝ) * (a - ξ) - δ ≤ q * (b - ξ) + δ := by
      linarith only [hd, mul_le_mul_of_nonneg_left hab pos.le]
    have bound := (Nat.cast_le.mpr (card_le_card upper)).trans (grid_upper h)
    linarith only [bound]

/-- The sharper bound for a Dirichlet approximation with denominator limit H. -/
theorem block_dirichlet (hq : 0 < q) (hp : Int.gcd p q = 1)
    {H : ℝ} (hH : 0 < H) (hα : |α - (p : ℝ) / q| ≤ 1 / (q * H)) (ξ : ℝ) (hab : a ≤ b) :
    |count q α ξ a b - (q : ℝ) * (b - a)| ≤ 1 + 2 * ((q : ℝ) / H) := by
  apply block_bound hq hp _ ξ hab
  calc
    _ ≤ (q : ℝ)^2 * (1 / (q * H)) := mul_le_mul_of_nonneg_left hα (sq_nonneg _)
    _ = _ := by field_simp

/-- An absolute error bound for an approximation within the inverse square. -/
theorem block (hq : 0 < q) (hp : Int.gcd p q = 1)
    (hα : |α - (p : ℝ) / q| ≤ 1 / (q : ℝ)^2) (ξ : ℝ) (hab : a ≤ b) :
    |count q α ξ a b - (q : ℝ) * (b - a)| ≤ 3 := by
  have h : (q : ℝ)^2 * |α - (p : ℝ) / q| ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ)^2)).mp hα
  have bound := block_bound hq hp h ξ hab
  norm_num at bound
  exact bound

theorem count_add (N L : ℕ) (α ξ a b : ℝ) :
    count (N + L) α ξ a b = count N α ξ a b + count L α (ξ + N * α) a b := by
  rw [count_eq_sum, count_eq_sum, count_eq_sum, sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_add, add_mul, ← add_assoc]

theorem count_mono {N L : ℕ} (h : N ≤ L) (α ξ a b : ℝ) :
    count N α ξ a b ≤ count L α ξ a b := by
  unfold count
  apply Nat.cast_le.mpr
  apply card_le_card
  rintro ⟨i,m⟩ hi
  obtain ⟨hi, h1, h2⟩ := mem_pairs.mp hi
  exact mem_pairs.mpr ⟨hi.trans_le h, h1, h2⟩

/-- The discrepancy adds over any number of complete blocks. -/
theorem blocks (hq : 0 < q) (hp : Int.gcd p q = 1)
    (hα : |α - (p : ℝ) / q| ≤ 1 / (q : ℝ)^2) (ξ : ℝ) (hab : a ≤ b) (N : ℕ) :
    |count (N * q) α ξ a b - (N : ℝ) * q * (b - a)| ≤ 3 * N := by
  induction N with
  | zero => simp [count_eq_sum]
  | succ N ih =>
    have h := block hq hp hα (ξ + (↑(N * q) : ℝ) * α) hab
    rw [Nat.succ_mul, count_add, Nat.cast_succ, abs_le]
    rw [abs_le] at ih h
    constructor <;> linarith

/-- The last incomplete block is bounded by the next whole block. -/
theorem segment (hq : 0 < q) (hp : Int.gcd p q = 1)
    (hα : |α - (p : ℝ) / q| ≤ 1 / (q : ℝ)^2) (ξ : ℝ) (hab : a ≤ b) (L : ℕ) :
    |count L α ξ a b - (L : ℝ) * (b - a)| ≤
      3 * ((L : ℝ) / q + 1) + (q : ℝ) * (b - a) := by
  let N := L / q
  have lo : N * q ≤ L := Nat.div_mul_le_self L q
  have hi : L ≤ (N + 1) * q := by
    dsimp [N]
    rw [Nat.succ_mul, Nat.mul_comm (L / q)]
    have := Nat.div_add_mod L q
    have := Nat.mod_lt L hq
    omega
  have l : (N : ℝ) * q ≤ L := by exact_mod_cast lo
  have u : (L : ℝ) ≤ ((N : ℝ) + 1) * q := by exact_mod_cast hi
  have d : (N : ℝ) ≤ L / (q : ℝ) := (le_div_iff₀ (by positivity : (0 : ℝ) < q)).mpr l
  have minCount := count_mono lo α ξ a b
  have maxCount := count_mono hi α ξ a b
  have minBound := (abs_le.mp (blocks hq hp hα ξ hab N)).1
  have maxBound := (abs_le.mp (blocks hq hp hα ξ hab (N + 1))).2
  rw [Nat.cast_add, Nat.cast_one] at maxBound
  rw [abs_le]
  constructor
  · linarith only [d, minCount, minBound, mul_le_mul_of_nonneg_right u (sub_nonneg.mpr hab)]
  · linarith only [d, maxCount, maxBound, mul_le_mul_of_nonneg_right l (sub_nonneg.mpr hab)]

theorem count_Ico (L : ℕ) (α ξ a b : ℝ) (u : ℤ) :
    count L α (ξ + u * α) a b =
      ∑ j ∈ Ico u (u + L), ((lifts (ξ + j * α) a b).card : ℝ) := by
  rw [count_eq_sum]
  refine sum_bij (fun i _ => u + (i : ℤ)) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_range.mp hi
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i _ j _ e
    omega
  · intro j hj
    obtain ⟨h, k⟩ := mem_Ico.mp hj
    exact ⟨(j - u).toNat, mem_range.mpr (by omega), by omega⟩
  · intro i _
    rw [Int.cast_add, Int.cast_natCast, add_mul, ← add_assoc]

/-- Any consecutive interval of integer indices, including negative starts. -/
theorem segment_Ico (hq : 0 < q) (hp : Int.gcd p q = 1)
    (hα : |α - (p : ℝ) / q| ≤ 1 / (q : ℝ)^2) (ξ : ℝ) (hab : a ≤ b)
    {u v : ℤ} (huv : u ≤ v) :
    |(∑ j ∈ Ico u v, ((lifts (ξ + j * α) a b).card : ℝ)) - ((v : ℝ) - u) * (b - a)| ≤
      3 * (((v : ℝ) - u) / q + 1) + (q : ℝ) * (b - a) := by
  have h := segment hq hp hα (ξ + u * α) hab (v - u).toNat
  have e : (((v - u).toNat : ℕ) : ℝ) = (v : ℝ) - u := by
    exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr huv)
  rw [count_Ico, show u + ((v - u).toNat : ℤ) = v by omega, e] at h
  exact h


end UVGrid
