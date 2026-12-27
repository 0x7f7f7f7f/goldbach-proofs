import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastRectangle

/-!
按其余边的整数等价类分组。先精确求出整数区间上方的几何级数，
再把拆边前的一重求和与拆边后的二重求和作比较。
-/
noncomputable section
namespace ContrastOrbitMass

open ContrastExchange ContrastRectangle Finset
open scoped Classical

def norm (q : ℝ) := (1-q)/(1+q)

def kernel (q : ℝ) (l r t : ℤ) := norm q * q^(gap l r t).toNat

def factor (q : ℝ) (l r : ℤ) := 1 + norm q * ((r : ℝ)-l)

variable {q : ℝ} {l r : ℤ}

theorem norm_pos (ha : 0 ≤ q) (hb : q < 1) : 0 < norm q :=
  div_pos (sub_pos.mpr hb) (by linarith)

theorem symmetric {p : ℝ} (ha : 0 < p) (hb : 2*p < 1) :
    0 < p/(1-p) ∧ p/(1-p) < 1 ∧ norm (p/(1-p)) = 1-2*p := by
  have h : 0 < 1-p := by linarith
  refine ⟨div_pos ha h,(div_lt_one h).mpr (by linarith),?_⟩
  unfold norm
  field_simp
  ring

theorem interval (ha : 0 ≤ q) (hb : q < 1) (hl : l ≤ r) :
    HasSum (kernel q l r) (factor q l r) := by
  let f (z : ℤ) := kernel q l r (l+z)
  let k := (r-l).toNat
  have ek : (k : ℤ) = r-l := Int.toNat_of_nonneg (by omega)
  have h := hasSum_geometric_of_lt_one ha hb
  have tail : HasSum (fun n : ℕ => f ↑(n+k)) (norm q * (1-q)⁻¹) := by
    refine (h.mul_left (norm q)).congr_fun fun n => ?_
    dsimp [f,kernel]
    rw [show (gap l r (l+(↑n+↑k))).toNat = n by unfold gap; omega]
  have mid : ∑ i ∈ Finset.range k, f i = (k : ℝ) * norm q := by
    rw [sum_congr (g := fun _ => norm q) rfl (fun i hi => ?_), sum_const, card_range, nsmul_eq_mul]
    have z := mem_range.mp hi
    dsimp [f,kernel]
    rw [show (gap l r (l+i)).toNat = 0 by unfold gap; omega,pow_zero,mul_one]
  have right := (hasSum_nat_add_iff (f := fun i : ℕ => f i) k).mp tail
  rw [mid] at right
  have left : HasSum (fun n : ℕ => f (-(↑n+1))) ((norm q*q) * (1-q)⁻¹) := by
    refine (h.mul_left (norm q*q)).congr_fun fun n => ?_
    dsimp [f,kernel]
    rw [show (gap l r (l+-(↑n+1))).toNat = n+1 by unfold gap; omega,pow_succ]
    ring
  have eq : norm q * (1-q)⁻¹ + (k : ℝ)*norm q + norm q*q*(1-q)⁻¹ = factor q l r := by
    have eqk : (k : ℝ) = (r : ℝ)-l := by exact_mod_cast ek
    have p1 : 0 < 1+q := by linarith
    have p2 := sub_pos.mpr hb
    unfold factor norm
    rw [eqk]
    field_simp
    ring
  rw [← eq, ← (Equiv.addLeft l).hasSum_iff]
  refine (right.int_rec left).congr_fun fun x => ?_
  cases x <;> rfl

private theorem absolute (ha : 0 ≤ q) (hb : q < 1) (hl : l ≤ r) :
    Summable (fun x => ‖kernel q l r x‖) := by
  have h (x) : 0 ≤ kernel q l r x := mul_nonneg (norm_pos ha hb).le (pow_nonneg ha _)
  simp only [Real.norm_eq_abs, abs_of_nonneg (h _)]
  exact (interval ha hb hl).summable

theorem product (ha : 0 ≤ q) (hb : q < 1) {a b : ℤ} (hl : l ≤ r) (he : a ≤ b) :
    HasSum (fun v : ℤ × ℤ => kernel q l r v.1 * kernel q a b v.2)
      (factor q l r * factor q a b) :=
  (interval ha hb hl).mul (interval ha hb he)
    (summable_mul_of_summable_norm (absolute ha hb hl) (absolute ha hb he))

theorem larger {a b c d : ℤ} (ab : a ≤ b) (cd : c ≤ d) (sz : b-a+(d-c) = r-l) :
    factor q l r ≤ factor q a b * factor q c d := by
  have h : (b : ℝ)-a+(d-c) = (r : ℝ)-l := by exact_mod_cast sz
  have i : (0 : ℝ) ≤ (b : ℝ)-a := sub_nonneg.mpr (by exact_mod_cast ab)
  have j : (0 : ℝ) ≤ (d : ℝ)-c := sub_nonneg.mpr (by exact_mod_cast cd)
  unfold factor
  rw [← h]
  nlinarith only [mul_nonneg (sq_nonneg (norm q)) (mul_nonneg i j)]

variable {V : Type} {F : (V → ℤ) → ℤ} {M : ℤ}

/-- 不要求某次估计选择哪一个平局解，只比较每个整数等价类所能取到的最大质量。 -/
theorem split (ha : 0 ≤ q) (hb : q < 1) (h : Rules F)
    (base : ∀ g, M ≤ F g) (pos : 0 ≤ M) (w u v : V)
    (hl : ∃ g, F g = M ∧ g v - g u = l) (hr : ∃ g, F g = M ∧ g v - g u = r)
    (bounds : ∀ g, F g = M → l ≤ g v - g u ∧ g v - g u ≤ r)
    (a : ℤ → ℝ) (b : ℤ × ℤ → ℝ)
    (one : ∀ t, ∃ g, a t ≤ norm q * q^(F g + |g v-g u-t|).toNat)
    (two : ∀ s t g, norm q ^ 2 * q^(F g + |g u-g w-s| + |g v-g w-t|).toNat ≤ b (s,t))
    {A B : ℝ} (hA : HasSum a A) (hB : HasSum b B) : A ≤ B := by
  obtain ⟨x,hx,ex⟩ := hl
  obtain ⟨y,hy,ey⟩ := hr
  have lr := show l ≤ r by simpa only [ex] using (bounds x hx).2
  obtain ⟨R⟩ := rectangle h base w u v hx hy ex ey lr
  have nn := (norm_pos ha hb).le
  have nn' (t u v) : 0 ≤ gap t u v := le_max_left _ _
  refine le_trans (b := q^M.toNat * factor q l r) ?_ ?_
  · refine hasSum_le (fun t => ?_) hA ((interval ha hb lr).mul_left _)
    obtain ⟨g,hg⟩ := one t
    have f := lower h base u v ⟨x,hx,ex⟩ ⟨y,hy,ey⟩ bounds t g
    refine hg.trans ?_
    unfold kernel
    rw [mul_left_comm, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha hb.le
      (by have e := nn' l r t; omega)) nn
  refine le_trans (mul_le_mul_of_nonneg_left (larger R.xord R.yord R.size) (pow_nonneg ha _)) ?_
  refine hasSum_le (fun t => ?_) ((product ha hb R.xord R.yord).mul_left _) hB
  obtain ⟨i,j⟩ := t
  obtain ⟨g,hg⟩ := split_cost R i j
  refine le_trans ?_ (two i j g)
  change q^M.toNat * (kernel q R.left R.right i * kernel q R.low R.high j) ≤ _
  unfold kernel
  rw [mul_mul_mul_comm, ← sq, mul_left_comm, ← pow_add, ← pow_add]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha hb.le ?_) (sq_nonneg _)
  have e := nn' R.left R.right i
  have f := nn' R.low R.high j
  omega

end ContrastOrbitMass
