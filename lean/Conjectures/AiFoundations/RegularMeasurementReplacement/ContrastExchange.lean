import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastAtoms

/-!
整数势的绝对值损失。逐边证明两个势能交换一层高度，给出最优点差区间之外的代价。
-/
noncomputable section
namespace ContrastExchange

open Finset
open scoped Classical

variable {V E : Type}

/-- 从高于指定差值的每一点搬走一单位。 -/
def step (x y : V → ℤ) (c : ℤ) (v : V) : ℤ :=
  if c < y v - x v then 1 else 0

structure Rules (F : (V → ℤ) → ℤ) : Prop where
  add (x : V → ℤ) (c : ℤ) : F (fun i => x i + c) = F x
  lattice (x y : V → ℤ) :
    F (fun i => min (x i) (y i)) + F (fun i => max (x i) (y i)) ≤ F x + F y
  exchange (x y : V → ℤ) (c : ℤ) :
    F (x + step x y c) + F (y - step x y c) ≤ F x + F y

def loss [Fintype E] (a b : E → V) (z : E → ℤ) (g : V → ℤ) : ℤ :=
  ∑ i, |g (b i) - g (a i) - z i|

private theorem crossing (r s t u z : ℤ) :
    |min r t - min s u - z| + |max r t - max s u - z| ≤
    |r-s-z| + |t-u-z| := by
  simp only [abs_eq_max_neg]
  omega

private theorem transfer (r s t u z c : ℤ) :
    |r + (if c < t-r then 1 else 0) - (s + (if c < u-s then 1 else 0)) - z| +
    |t - (if c < t-r then 1 else 0) - (u - (if c < u-s then 1 else 0)) - z| ≤
    |r-s-z| + |t-u-z| := by
  simp only [abs_eq_max_neg]
  split_ifs <;> omega

theorem rules [Fintype E] (a b : E → V) (z : E → ℤ) : Rules (loss a b z) := by
  constructor
  · intro x c
    unfold loss
    exact sum_congr rfl fun i _ => by simp
  · intro x y
    unfold loss
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i _ => crossing _ _ _ _ _
  · intro x y c
    unfold loss
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i _ => transfer _ _ _ _ _ _

variable {F : (V → ℤ) → ℤ} {M : ℤ} {x y : V → ℤ}

theorem lattice (h : Rules F) (base : ∀ g, M ≤ F g) (hx : F x = M) (hy : F y = M) :
    F (fun i => min (x i) (y i)) = M ∧ F (fun i => max (x i) (y i)) = M := by
  have h1 := base (fun i => min (x i) (y i))
  have h2 := base (fun i => max (x i) (y i))
  have h3 := h.lattice x y
  omega

/-- 若最优点差最多为 b，候选势每超出一单位，代价就至少多一。 -/
theorem excess (h : Rules F) (base : ∀ g, M ≤ F g) (u v : V)
    (hx : F x = M) (top : ∀ g, F g = M → g v - g u ≤ x v - x u)
    (n : ℕ) (y : V → ℤ) (far : x v - x u + n ≤ y v - y u) :
    M + n ≤ F y := by
  induction n generalizing y with
  | zero => simpa using base y
  | succ n ih =>
    let w := step x y (y u - x u)
    have hu : w u = 0 := ite_eq_right (lt_irrefl _)
    have hv : w v = 1 := ite_eq_left (by omega)
    have first : M < F (x+w) := by
      apply lt_of_le_of_ne (base _)
      intro he
      have he' := top (x+w) he.symm
      simp only [Pi.add_apply, hu, hv] at he'
      omega
    have second := ih (y-w) (by simp only [Pi.sub_apply, hu, hv]; omega)
    have both : F (x+w) + F (y-w) ≤ F x + F y := h.exchange x y _
    omega

def gap (l r t : ℤ) := max 0 (max (l-t) (t-r))

/-- 对新读数 t，任何势及残差都至少要支付到最优区间的距离。 -/
theorem lower (h : Rules F) (base : ∀ g, M ≤ F g) (u v : V) {l r : ℤ}
    (hl : ∃ g, F g = M ∧ g v - g u = l) (hr : ∃ g, F g = M ∧ g v - g u = r)
    (bounds : ∀ g, F g = M → l ≤ g v - g u ∧ g v - g u ≤ r)
    (t : ℤ) (y : V → ℤ) : M + gap l r t ≤ F y + |y v - y u - t| := by
  obtain ⟨a, ha, ea⟩ := hl
  obtain ⟨b, hb, eb⟩ := hr
  have cy : M ≤ F y := base _
  have low : M + (l-(y v-y u)) ≤ F y := by
    by_cases lt : y v-y u < l
    · have e := excess h base v u ha
        (fun g hg => by have z := (bounds g hg).1; omega)
        (l-(y v-y u)).toNat y (by omega)
      omega
    omega
  have high : M + (y v-y u - r) ≤ F y := by
    by_cases ht : r < y v-y u
    · have e := excess h base u v hb
        (fun g hg => by have z := (bounds g hg).2; omega)
        (y v-y u-r).toNat y (by omega)
      omega
    omega
  unfold gap
  rw [abs_eq_max_neg]
  omega

end ContrastExchange
