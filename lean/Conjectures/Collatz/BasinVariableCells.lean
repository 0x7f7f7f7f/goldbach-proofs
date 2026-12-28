import Mathlib
import Conjectures.Collatz.AffineEntryTable.ScaleMatch
import Conjectures.Collatz.AffineEntryTable.LogSeparation
import Conjectures.Collatz.ImageJointContraction

namespace BasinCellsProof

open Finset

def Tc (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- odd count of the first `u` steps -/
def oddw (u x : ℕ) : ℕ := (Finset.range u).sum (fun i => Tc^[i] x % 2)

theorem Tc_shift (A k c : ℕ) :
    Tc (A + 2 ^ (k + 1) * c) = Tc A + 2 ^ k * 3 ^ (A % 2) * c ∧
      (A + 2 ^ (k + 1) * c) % 2 = A % 2 := by
  have e : 2 ^ (k + 1) * c = 2 * (2 ^ k * c) := by ring
  have e3 : 2 ^ k * 3 ^ (A % 2) * c = 3 ^ (A % 2) * (2 ^ k * c) := by ring
  rw [e, e3]
  generalize 2 ^ k * c = D
  have hpar : (A + 2 * D) % 2 = A % 2 := by omega
  refine ⟨?_, hpar⟩
  unfold Tc
  rw [hpar]
  rcases Nat.mod_two_eq_zero_or_one A with h | h
  · simp only [h, ite_true, pow_zero, mul_one]
    omega
  · simp only [h, one_ne_zero, ite_false, pow_one]
    omega

theorem oddw_succ (u x : ℕ) : oddw (u + 1) x = oddw u x + Tc^[u] x % 2 := by
  unfold oddw; rw [Finset.sum_range_succ]

theorem iter_shift (h x c : ℕ) : ∀ i ≤ h,
    Tc^[i] (x + 2 ^ h * c) = Tc^[i] x + 2 ^ (h - i) * 3 ^ (oddw i x) * c ∧
      oddw i (x + 2 ^ h * c) = oddw i x := by
  intro i
  induction i with
  | zero => intro _; simp [oddw]
  | succ i ih =>
    intro hi
    obtain ⟨e1, e2⟩ := ih (by omega)
    have hk : h - i = (h - (i + 1)) + 1 := by omega
    rw [hk] at e1
    obtain ⟨s1, s2⟩ := Tc_shift (Tc^[i] x) (h - (i + 1)) (3 ^ (oddw i x) * c)
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e1, mul_assoc, s1,
        oddw_succ, pow_add]
      ring
    · rw [oddw_succ, oddw_succ, e2, e1, mul_assoc, s2]

theorem Tc_half (n : ℕ) : n ≤ 2 * Tc n := by
  unfold Tc; split_ifs <;> omega

theorem iter_half (x : ℕ) : ∀ i, x ≤ 2 ^ i * Tc^[i] x := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := Tc_half (Tc^[i] x)
    rw [pow_succ]
    have h2 : 2 ^ i * Tc^[i] x ≤ 2 ^ i * (2 * Tc (Tc^[i] x)) := Nat.mul_le_mul_left _ this
    calc x ≤ 2 ^ i * Tc^[i] x := ih
      _ ≤ 2 ^ i * (2 * Tc (Tc^[i] x)) := h2
      _ = 2 ^ i * 2 * Tc (Tc^[i] x) := by ring

theorem iter_high {t h x : ℕ} (hx : t * 2 ^ h < x) : ∀ i ≤ h, t < Tc^[i] x := by
  intro i hi
  have h1 := iter_half x i
  have h2 : 2 ^ i ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hi
  by_contra hc
  push_neg at hc
  have : 2 ^ i * Tc^[i] x ≤ 2 ^ h * t := Nat.mul_le_mul h2 hc
  nlinarith

theorem oddw_add (h u x : ℕ) : oddw (h + u) x = oddw h x + oddw u (Tc^[h] x) := by
  unfold oddw
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show h + i = i + h by ring, Function.iterate_add_apply]

/-- record relation, as in the task -/
def Rec (S : Finset ℕ) (x v u w : ℕ) : Prop :=
  v ∈ S ∧ Tc^[u] x = v ∧ (∀ j : ℕ, j < u → Tc^[j] x ∉ S) ∧ w = oddw u x

/-- Two starts above `t*2^h` with equal `h`-step label share every record. -/
theorem rec_iff_of_label {S : Finset ℕ} {t h x y : ℕ} (hS : ∀ s ∈ S, s ≤ t)
    (hx : t * 2 ^ h < x) (hy : t * 2 ^ h < y)
    (e1 : Tc^[h] x = Tc^[h] y) (e2 : oddw h x = oddw h y) (v u w : ℕ) :
    Rec S x v u w ↔ Rec S y v u w := by
  have key : ∀ a b : ℕ, t * 2 ^ h < a → t * 2 ^ h < b → Tc^[h] a = Tc^[h] b →
      oddw h a = oddw h b → Rec S a v u w → Rec S b v u w := by
    intro a b ha hb f1 f2 ⟨hv, hu, hj, hw⟩
    have hhu : h < u := by
      by_contra hc
      push_neg at hc
      have := iter_high ha u hc
      have := hS _ (hu ▸ hv)
      omega
    obtain ⟨d, rfl⟩ : ∃ d, u = h + d := ⟨u - h, by omega⟩
    refine ⟨hv, ?_, ?_, ?_⟩
    · rw [show h + d = d + h by ring, Function.iterate_add_apply, ← f1, ← Function.iterate_add_apply, show d + h = h + d by ring]
      exact hu
    · intro j hj'
      by_cases hjh : j ≤ h
      · intro hm
        have := iter_high hb j hjh
        have := hS _ hm
        omega
      · obtain ⟨e, rfl⟩ : ∃ e, j = h + e := ⟨j - h, by omega⟩
        have := hj (h + e) hj'
        rw [show h + e = e + h by ring, Function.iterate_add_apply, ← f1, ← Function.iterate_add_apply,
          show e + h = h + e by ring]
        exact this
    · rw [hw, oddw_add, oddw_add, f1, f2]
  exact ⟨key x y hx hy e1 e2, key y x hy hx e1.symm e2.symm⟩

theorem rec_unique {S : Finset ℕ} {x v u w v' u' w' : ℕ} (h1 : Rec S x v u w)
    (h2 : Rec S x v' u' w') : v = v' ∧ u = u' ∧ w = w' := by
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  have hu : u = u' := by
    rcases lt_trichotomy u u' with h | h | h
    · exact absurd (b1 ▸ a1) (c2 u h)
    · exact h
    · exact absurd (b2 ▸ a2) (c1 u' h)
  subst hu
  exact ⟨b1.symm.trans b2, rfl, d1.trans d2.symm⟩

open Classical

noncomputable def ind (S : Finset ℕ) (m x v r s : ℕ) : ℝ :=
  if ∃ u w : ℕ, u % m = r ∧ w % m = s ∧ Rec S x v u w then 1 else 0

noncomputable def cellv (S : Finset ℕ) (m a c v r s : ℕ) : ℝ :=
  if ∃ u w : ℕ, u % m = r ∧ w % m = s ∧ ∀ x ∈ Finset.Ioc a c, Rec S x v u w
  then ((c - a : ℕ) : ℝ) else 0

theorem ind_nonneg (S : Finset ℕ) (m x v r s : ℕ) : 0 ≤ ind S m x v r s := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (S : Finset ℕ) (m x v r s : ℕ) : ind S m x v r s ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_sum_le (S : Finset ℕ) (m x : ℕ) :
    (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, ind S m x v r s) ≤ 1 := by
  by_cases hx : ∃ v u w, Rec S x v u w
  · obtain ⟨v0, u0, w0, h0⟩ := hx
    have hz : ∀ v r s, (v ≠ v0 ∨ r ≠ u0 % m ∨ s ≠ w0 % m) → ind S m x v r s = 0 := by
      intro v r s hne
      unfold ind
      rw [if_neg]
      rintro ⟨u, w, hr, hs, hR⟩
      obtain ⟨e1, e2, e3⟩ := rec_unique hR h0
      rcases hne with h | h | h
      · exact h e1
      · exact h (by rw [← hr, e2])
      · exact h (by rw [← hs, e3])
    rw [Finset.sum_eq_single v0
      (fun v _ hv => Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero
        (fun s _ => hz v r s (Or.inl hv))))
      (fun h => absurd h0.1 h)]
    by_cases hr0 : u0 % m ∈ Finset.range m
    · rw [Finset.sum_eq_single (u0 % m)
        (fun r _ hr => Finset.sum_eq_zero (fun s _ => hz v0 r s (Or.inr (Or.inl hr))))
        (fun h => absurd hr0 h)]
      by_cases hs0 : w0 % m ∈ Finset.range m
      · rw [Finset.sum_eq_single (w0 % m)
          (fun s _ hs => hz v0 (u0 % m) s (Or.inr (Or.inr hs))) (fun h => absurd hs0 h)]
        exact ind_le_one S m x _ _ _
      · rw [Finset.sum_eq_zero (fun s hs => hz v0 (u0 % m) s
          (Or.inr (Or.inr (fun e => hs0 (e ▸ hs)))))]
        norm_num
    · rw [Finset.sum_eq_zero (fun r hr => Finset.sum_eq_zero (fun s _ => hz v0 r s
          (Or.inr (Or.inl (fun e => hr0 (e ▸ hr))))))]
      norm_num
  · have : ∀ v r s, ind S m x v r s = 0 := by
      intro v r s
      unfold ind
      rw [if_neg]
      rintro ⟨u, w, _, _, hR⟩
      exact hx ⟨v, u, w, hR⟩
    simp [this]

theorem cellv_le (S : Finset ℕ) (m a c v r s : ℕ) (hac : a < c) :
    cellv S m a c v r s ≤ ((c - a : ℕ) : ℝ) * ind S m (a + 1) v r s := by
  unfold cellv ind
  split_ifs with h1 h2
  · simp
  · exfalso
    obtain ⟨u, w, hr, hs, hR⟩ := h1
    exact h2 ⟨u, w, hr, hs, hR (a + 1) (by simp [Finset.mem_Ioc]; omega)⟩
  · simp
  · simp

theorem cellv_nonneg (S : Finset ℕ) (m a c v r s : ℕ) : 0 ≤ cellv S m a c v r s := by
  unfold cellv; split_ifs <;> positivity

theorem cellv_sum_le (S : Finset ℕ) (m a c : ℕ) (hac : a < c) :
    (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, cellv S m a c v r s)
      ≤ ((c - a : ℕ) : ℝ) := by
  calc (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, cellv S m a c v r s)
      ≤ ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          ((c - a : ℕ) : ℝ) * ind S m (a + 1) v r s := by
        gcongr with v _ r _ s _
        exact cellv_le S m a c v r s hac
    _ = ((c - a : ℕ) : ℝ) * ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          ind S m (a + 1) v r s := by
        simp only [Finset.mul_sum]
    _ ≤ ((c - a : ℕ) : ℝ) * 1 := by
        gcongr
        exact ind_sum_le S m (a + 1)
    _ = _ := mul_one _

theorem cellv_uniform (S : Finset ℕ) (m a c v r s : ℕ) (hac : a < c)
    (hu : ∀ x ∈ Finset.Ioc a c, ∀ v u w, Rec S x v u w ↔ Rec S (a + 1) v u w) :
    cellv S m a c v r s = ∑ x ∈ Finset.Ioc a c, ind S m x v r s := by
  have hmem : a + 1 ∈ Finset.Ioc a c := by simp [Finset.mem_Ioc]; omega
  have hind : ∀ x ∈ Finset.Ioc a c, ind S m x v r s = ind S m (a + 1) v r s := by
    intro x hx
    unfold ind
    congr 1
    apply propext
    constructor
    · rintro ⟨u, w, h1, h2, h3⟩; exact ⟨u, w, h1, h2, (hu x hx v u w).mp h3⟩
    · rintro ⟨u, w, h1, h2, h3⟩; exact ⟨u, w, h1, h2, (hu x hx v u w).mpr h3⟩
  rw [Finset.sum_congr rfl hind, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  unfold cellv ind
  split_ifs with h1 h2
  · simp
  · exfalso
    obtain ⟨u, w, hr, hs, hR⟩ := h1
    exact h2 ⟨u, w, hr, hs, hR (a + 1) hmem⟩
  · exfalso
    rename_i hq
    obtain ⟨u, w, hr, hs, hR⟩ := hq
    exact h1 ⟨u, w, hr, hs, fun x hx => (hu x hx v u w).mpr hR⟩
  · simp

theorem cell_err_le (S : Finset ℕ) (m a c : ℕ) (hac : a < c) :
    (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
      |cellv S m a c v r s - ∑ x ∈ Finset.Ioc a c, ind S m x v r s|) ≤ 2 * ((c - a : ℕ) : ℝ) := by
  calc (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
      |cellv S m a c v r s - ∑ x ∈ Finset.Ioc a c, ind S m x v r s|)
      ≤ ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          (cellv S m a c v r s + ∑ x ∈ Finset.Ioc a c, ind S m x v r s) := by
        gcongr with v _ r _ s _
        rw [abs_le]
        have := cellv_nonneg S m a c v r s
        have : 0 ≤ ∑ x ∈ Finset.Ioc a c, ind S m x v r s :=
          Finset.sum_nonneg (fun x _ => ind_nonneg S m x v r s)
        constructor <;> linarith
    _ = (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, cellv S m a c v r s)
        + ∑ x ∈ Finset.Ioc a c, ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
            ind S m x v r s := by
        simp only [Finset.sum_add_distrib]
        congr 1
        have c1 : (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
            ∑ x ∈ Finset.Ioc a c, ind S m x v r s) = ∑ v ∈ S, ∑ r ∈ Finset.range m,
            ∑ x ∈ Finset.Ioc a c, ∑ s ∈ Finset.range m, ind S m x v r s :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        have c2 : (∑ v ∈ S, ∑ r ∈ Finset.range m,
            ∑ x ∈ Finset.Ioc a c, ∑ s ∈ Finset.range m, ind S m x v r s) = ∑ v ∈ S,
            ∑ x ∈ Finset.Ioc a c, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m, ind S m x v r s :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        rw [c1, c2, Finset.sum_comm]
    _ ≤ ((c - a : ℕ) : ℝ) + ∑ x ∈ Finset.Ioc a c, (1 : ℝ) := by
        gcongr with x _
        · exact cellv_sum_le S m a c hac
        · exact ind_sum_le S m x
    _ = 2 * ((c - a : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]; ring

theorem sum_cells (f : ℕ → ℝ) (p : ℕ → ℕ) : ∀ b : ℕ, (∀ j, j < b → p j ≤ p (j + 1)) →
    (∑ j ∈ Finset.range b, ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), f x)
      = ∑ x ∈ Finset.Ioc (p 0) (p b), f x ∧ p 0 ≤ p b := by
  intro b
  induction b with
  | zero => intro _; simp
  | succ b ih =>
    intro hp
    obtain ⟨e, le⟩ := ih (fun j hj => hp j (by omega))
    have hb := hp b (by omega)
    refine ⟨?_, le.trans hb⟩
    rw [Finset.sum_range_succ, e, Finset.sum_Ioc_consecutive f le hb]

/-! ## Windows of `h`-step labels -/

def lab (h y : ℕ) : ℕ × ℕ := (Tc^[h] y, oddw h y)

def badw (h D y : ℕ) : Prop := 1 < ((Finset.range D).image (fun i => lab h (y + i))).card

noncomputable def gw (N L h x : ℕ) : ℝ :=
  if x < N + L then 1 else (if badw h (2 * L) (x - L) then 1 else 0)

theorem gw_nonneg (N L h x : ℕ) : 0 ≤ gw N L h x := by
  unfold gw; split_ifs <;> norm_num

theorem window_eq {h D y i j : ℕ} (hnb : ¬ badw h D y) (hi : i < D) (hj : j < D) :
    lab h (y + i) = lab h (y + j) := by
  unfold badw at hnb
  push_neg at hnb
  exact Finset.card_le_one.mp hnb _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))
    _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))

theorem cell_err_g (S : Finset ℕ) {t m h L a c : ℕ} (hS : ∀ s ∈ S, s ≤ t)
    (hac : a < c) (hcL : c ≤ a + L) :
    (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
      |cellv S m a c v r s - ∑ x ∈ Finset.Ioc a c, ind S m x v r s|)
      ≤ ∑ x ∈ Finset.Ioc a c, 2 * gw (t * 2 ^ h) L h x := by
  by_cases hall : ∀ x ∈ Finset.Ioc a c, 1 ≤ gw (t * 2 ^ h) L h x
  · calc _ ≤ 2 * ((c - a : ℕ) : ℝ) := cell_err_le S m a c hac
      _ = ∑ x ∈ Finset.Ioc a c, 2 * (1 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
      _ ≤ _ := by
          gcongr with x hx
          exact hall x hx
  · push_neg at hall
    obtain ⟨x0, hx0, hg⟩ := hall
    obtain ⟨hx0a, hx0c⟩ := Finset.mem_Ioc.mp hx0
    unfold gw at hg
    have hge : ¬ x0 < t * 2 ^ h + L := by
      intro hlt; rw [if_pos hlt] at hg; norm_num at hg
    rw [if_neg hge] at hg
    have hnb : ¬ badw h (2 * L) (x0 - L) := by
      intro hb; rw [if_pos hb] at hg; norm_num at hg
    push_neg at hge
    have hlab : ∀ x ∈ Finset.Ioc a c, lab h x = lab h (a + 1) := by
      intro x hx
      obtain ⟨hxa, hxc⟩ := Finset.mem_Ioc.mp hx
      have e1 : x = (x0 - L) + (x - (x0 - L)) := by omega
      have e2 : a + 1 = (x0 - L) + (a + 1 - (x0 - L)) := by omega
      rw [e1, e2]
      exact window_eq hnb (by omega) (by omega)
    have hunif : ∀ x ∈ Finset.Ioc a c, ∀ v u w, Rec S x v u w ↔ Rec S (a + 1) v u w := by
      intro x hx v u w
      obtain ⟨hxa, hxc⟩ := Finset.mem_Ioc.mp hx
      have hl := hlab x hx
      unfold lab at hl
      exact rec_iff_of_label hS (by omega) (by omega) (Prod.mk.inj hl).1 (Prod.mk.inj hl).2 v u w
    have hz : ∀ v r s, cellv S m a c v r s - ∑ x ∈ Finset.Ioc a c, ind S m x v r s = 0 := by
      intro v r s
      rw [cellv_uniform S m a c v r s hac hunif, sub_self]
    simp only [hz, abs_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg (fun x _ => by have := gw_nonneg (t * 2 ^ h) L h x; linarith)

theorem gw_sum_le (N L h M : ℕ) (hL : 0 < L) :
    (∑ x ∈ Finset.Ioc 0 M, gw N L h x) ≤
      ((N + L : ℕ) : ℝ) + (((Finset.range M).filter (fun y => badw h (2 * L) y)).card : ℝ) := by
  have split : ∀ x, gw N L h x = (if x < N + L then (1 : ℝ) else 0) +
      (if N + L ≤ x ∧ badw h (2 * L) (x - L) then (1 : ℝ) else 0) := by
    intro x
    unfold gw
    by_cases h1 : x < N + L
    · rw [if_pos h1, if_pos h1, if_neg (by omega)]; ring
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : badw h (2 * L) (x - L)
      · rw [if_pos h2, if_pos ⟨by omega, h2⟩]; ring
      · rw [if_neg h2, if_neg (fun q => h2 q.2)]; ring
  simp only [split, Finset.sum_add_distrib, Finset.sum_boole]
  have c1 : ((Finset.Ioc 0 M).filter (fun x => x < N + L)).card ≤ N + L := by
    have : (Finset.Ioc 0 M).filter (fun x => x < N + L) ⊆ Finset.Ioc 0 (N + L) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ioc] at hx ⊢
      omega
    have := Finset.card_le_card this
    rw [Nat.card_Ioc] at this
    omega
  have c2 : ((Finset.Ioc 0 M).filter (fun x => N + L ≤ x ∧ badw h (2 * L) (x - L))).card ≤
      ((Finset.range M).filter (fun y => badw h (2 * L) y)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x - L)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hx
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
      exact ⟨by omega, hx.2.2⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Finset.mem_Ioc, Set.mem_setOf_eq] at hx hy
      simp only at hxy
      omega
  have c1' : (((Finset.Ioc 0 M).filter (fun x => x < N + L)).card : ℝ) ≤ ((N + L : ℕ) : ℝ) := by
    exact_mod_cast c1
  have c2' : (((Finset.Ioc 0 M).filter (fun x => N + L ≤ x ∧ badw h (2 * L) (x - L))).card : ℝ)
      ≤ (((Finset.range M).filter (fun y => badw h (2 * L) y)).card : ℝ) := by
    exact_mod_cast c2
  linarith

theorem cells_total (S : Finset ℕ) {t m h L X b : ℕ} (p : ℕ → ℕ) (hS : ∀ s ∈ S, s ≤ t)
    (hL : 0 < L) (hp : ∀ j : ℕ, j < b → p j < p (j + 1) ∧ p (j + 1) ≤ p j + L)
    (hpb : p b ≤ 2 * X) :
    (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
      |(∑ j ∈ Finset.range b, cellv S m (p j) (p (j + 1)) v r s)
        - ∑ x ∈ Finset.Ioc (p 0) (p b), ind S m x v r s|)
      ≤ 2 * (((t * 2 ^ h + L : ℕ) : ℝ) +
        (((Finset.range (2 * X)).filter (fun y => badw h (2 * L) y)).card : ℝ)) := by
  have hmono : ∀ j, j < b → p j ≤ p (j + 1) := fun j hj => (hp j hj).1.le
  have tele := fun (f : ℕ → ℝ) => sum_cells f p b hmono
  calc _ = ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
        |∑ j ∈ Finset.range b, (cellv S m (p j) (p (j + 1)) v r s
          - ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), ind S m x v r s)| := by
        apply Finset.sum_congr rfl; intro v _
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.sum_sub_distrib, (tele (fun x => ind S m x v r s)).1]
    _ ≤ ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
        ∑ j ∈ Finset.range b, |cellv S m (p j) (p (j + 1)) v r s
          - ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), ind S m x v r s| := by
        gcongr with v _ r _ s _
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range b, ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
        |cellv S m (p j) (p (j + 1)) v r s
          - ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), ind S m x v r s| := by
        have c1 : (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
            ∑ j ∈ Finset.range b, |cellv S m (p j) (p (j + 1)) v r s
              - ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), ind S m x v r s|) =
            ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range b, ∑ s ∈ Finset.range m,
            |cellv S m (p j) (p (j + 1)) v r s
              - ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), ind S m x v r s| :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        have c2 : (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range b, ∑ s ∈ Finset.range m,
            |cellv S m (p j) (p (j + 1)) v r s
              - ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), ind S m x v r s|) =
            ∑ v ∈ S, ∑ j ∈ Finset.range b, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
            |cellv S m (p j) (p (j + 1)) v r s
              - ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), ind S m x v r s| :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        rw [c1, c2, Finset.sum_comm]
    _ ≤ ∑ j ∈ Finset.range b, ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), 2 * gw (t * 2 ^ h) L h x := by
        apply Finset.sum_le_sum
        intro j hj
        have := hp j (Finset.mem_range.mp hj)
        exact cell_err_g S hS this.1 this.2
    _ = ∑ x ∈ Finset.Ioc (p 0) (p b), 2 * gw (t * 2 ^ h) L h x :=
        (tele (fun x => 2 * gw (t * 2 ^ h) L h x)).1
    _ ≤ ∑ x ∈ Finset.Ioc 0 (2 * X), 2 * gw (t * 2 ^ h) L h x := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_Ioc] at hx ⊢
          omega
        · intro x _ _
          have := gw_nonneg (t * 2 ^ h) L h x
          linarith
    _ = 2 * ∑ x ∈ Finset.Ioc 0 (2 * X), gw (t * 2 ^ h) L h x := by rw [Finset.mul_sum]
    _ ≤ _ := by
        have := gw_sum_le (t * 2 ^ h) L h (2 * X) hL
        linarith

/-! ## Periodicity of windows -/

theorem lab_period (h y : ℕ) :
    lab h (y + 2 ^ h) = ((lab h y).1 + 3 ^ (lab h y).2, (lab h y).2) := by
  obtain ⟨e1, e2⟩ := iter_shift h y 1 h le_rfl
  unfold lab
  simp only [Nat.sub_self, pow_zero, one_mul, mul_one] at e1 e2
  rw [e1, e2]

theorem badw_period (h D y : ℕ) : badw h D (y + 2 ^ h) ↔ badw h D y := by
  unfold badw
  have : (Finset.range D).image (fun i => lab h (y + 2 ^ h + i)) =
      ((Finset.range D).image (fun i => lab h (y + i))).image
        (fun q : ℕ × ℕ => (q.1 + 3 ^ q.2, q.2)) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro i _
    simp only [Function.comp]
    rw [show y + 2 ^ h + i = (y + i) + 2 ^ h by ring, lab_period]
  rw [this, Finset.card_image_of_injective]
  rintro ⟨a, b⟩ ⟨c, d⟩ hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨h1, h2⟩ := hq
  subst h2
  have : a = c := by omega
  rw [this]

theorem periodic_mod {P : ℕ → Prop} {N : ℕ} (hP : ∀ y, P (y + N) ↔ P y) (y : ℕ) :
    P y ↔ P (y % N) := by
  have : ∀ q r, P (r + N * q) ↔ P r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + N * (q + 1) = (r + N * q) + N by ring, hP, ih]
  have e := this (y / N) (y % N)
  rw [Nat.mod_add_div] at e
  exact e

theorem periodic_count {P : ℕ → Prop} [DecidablePred P] {N : ℕ} (hN : 0 < N)
    (hP : ∀ y, P (y + N) ↔ P y) (M : ℕ) :
    ((Finset.range M).filter P).card ≤ (M / N + 1) * ((Finset.range N).filter P).card := by
  have hsub : ((Finset.range M).filter P).card ≤
      ((Finset.range (M / N + 1)) ×ˢ ((Finset.range N).filter P)).card := by
    apply Finset.card_le_card_of_injOn (fun y => (y / N, y % N))
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hy
      simp only [Finset.coe_product, Finset.coe_range, Finset.coe_filter, Set.mem_prod,
        Set.mem_Iio, Finset.mem_range, Set.mem_setOf_eq]
      refine ⟨?_, Nat.mod_lt _ hN, (periodic_mod hP y).mp hy.2⟩
      have := Nat.div_le_div_right (c := N) hy.1.le
      omega
    · intro y1 _ y2 _ he
      simp only [Prod.mk.injEq] at he
      rw [← Nat.div_add_mod y1 N, ← Nat.div_add_mod y2 N, he.1, he.2]
  rw [Finset.card_product, Finset.card_range] at hsub
  exact hsub

/-! ## Crude bounds -/

theorem cells_mass (S : Finset ℕ) {m L b : ℕ} (p : ℕ → ℕ)
    (hp : ∀ j : ℕ, j < b → p j < p (j + 1) ∧ p (j + 1) ≤ p j + L) :
    (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
      ∑ j ∈ Finset.range b, cellv S m (p j) (p (j + 1)) v r s) ≤ ((p b - p 0 : ℕ) : ℝ) := by
  have hmono : ∀ j, j < b → p j ≤ p (j + 1) := fun j hj => (hp j hj).1.le
  obtain ⟨e, le⟩ := sum_cells (fun _ => (1 : ℝ)) p b hmono
  have c1 : (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
      ∑ j ∈ Finset.range b, cellv S m (p j) (p (j + 1)) v r s) =
      ∑ j ∈ Finset.range b, ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
        cellv S m (p j) (p (j + 1)) v r s := by
    have c1 : (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
        ∑ j ∈ Finset.range b, cellv S m (p j) (p (j + 1)) v r s) =
        ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range b, ∑ s ∈ Finset.range m,
        cellv S m (p j) (p (j + 1)) v r s :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    have c2 : (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ j ∈ Finset.range b, ∑ s ∈ Finset.range m,
        cellv S m (p j) (p (j + 1)) v r s) =
        ∑ v ∈ S, ∑ j ∈ Finset.range b, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
        cellv S m (p j) (p (j + 1)) v r s :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [c1, c2, Finset.sum_comm]
  rw [c1]
  calc _ ≤ ∑ j ∈ Finset.range b, ((p (j + 1) - p j : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact cellv_sum_le S m _ _ (hp j (Finset.mem_range.mp hj)).1
    _ = ∑ j ∈ Finset.range b, ∑ x ∈ Finset.Ioc (p j) (p (j + 1)), (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    _ = _ := by rw [e, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]

theorem visit_sum_le (S : Finset ℕ) (x : ℕ) :
    (∑ v ∈ S, (if ∃ u w : ℕ, Rec S x v u w then (1 : ℝ) else 0)) ≤ 1 := by
  have := ind_sum_le S 1 x
  simp only [Finset.range_one, Finset.sum_singleton] at this
  convert this using 2 with v _
  unfold ind
  congr 1
  apply propext
  simp [Nat.mod_one]

theorem crude_bound (S : Finset ℕ) {m L b X : ℕ} (p : ℕ → ℕ) (F : ℕ → ℝ) (hm : 0 < m)
    (hX : 0 < X) (hp : ∀ j : ℕ, j < b → p j < p (j + 1) ∧ p (j + 1) ≤ p j + L)
    (hpb : p b ≤ 2 * X) (hF0 : ∀ v, 0 ≤ F v) (hFs : (∑ v ∈ S, F v) ≤ 2 * (X : ℝ)) :
    (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
      |(∑ j ∈ Finset.range b, cellv S m (p j) (p (j + 1)) v r s)
        - ((p b - p 0 : ℕ) : ℝ) * F v / (2 * (X : ℝ) * (m : ℝ) ^ 2)|) ≤ 4 * (X : ℝ) := by
  have hK : ((p b - p 0 : ℕ) : ℝ) ≤ 2 * X := by
    have : p b - p 0 ≤ 2 * X := by omega
    exact_mod_cast this
  have hK0 : (0 : ℝ) ≤ ((p b - p 0 : ℕ) : ℝ) := by positivity
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have mass := cells_mass S (m := m) p hp
  calc _ ≤ ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
        ((∑ j ∈ Finset.range b, cellv S m (p j) (p (j + 1)) v r s)
          + ((p b - p 0 : ℕ) : ℝ) * F v / (2 * (X : ℝ) * (m : ℝ) ^ 2)) := by
        gcongr with v _ r _ s _
        have h1 : 0 ≤ ∑ j ∈ Finset.range b, cellv S m (p j) (p (j + 1)) v r s :=
          Finset.sum_nonneg (fun j _ => cellv_nonneg S m _ _ v r s)
        have h2 : 0 ≤ ((p b - p 0 : ℕ) : ℝ) * F v / (2 * (X : ℝ) * (m : ℝ) ^ 2) := by
          have := hF0 v; positivity
        rw [abs_le]; constructor <;> linarith
    _ = (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          ∑ j ∈ Finset.range b, cellv S m (p j) (p (j + 1)) v r s)
        + ∑ v ∈ S, ((p b - p 0 : ℕ) : ℝ) * F v / (2 * (X : ℝ)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        congr 1
        apply Finset.sum_congr rfl; intro v _
        field_simp
    _ ≤ 2 * X + 2 * X := by
        gcongr
        · linarith
        · rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ (by positivity)]
          have := Finset.sum_nonneg (fun v (_ : v ∈ S) => hF0 v)
          nlinarith
    _ = 4 * X := by ring

/-! ## Links to the library definitions -/

theorem Tc_eq : Tc = AnchorFusion.T := by funext n; rfl

theorem record_iff (S : Finset ℕ) (x v u w : ℕ) :
    EntryTable.record S x v u w ↔ Rec S x v u w := by
  unfold EntryTable.record Rec oddw EntryTable.q
  rw [Tc_eq]

theorem sum_Ioc_shift (f : ℕ → ℝ) (a : ℕ) : ∀ k : ℕ,
    (∑ x ∈ Finset.Ioc a (a + k), f x) = ∑ j ∈ Finset.range k, f (a + j + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by ring, Finset.sum_Ioc_succ_top (by omega), ih,
      Finset.sum_range_succ]

theorem mark_eq_ite (P : Prop) : EntryTable.mark P = if P then 1 else 0 := by
  by_cases h : P
  · rw [EntryTable.mark_yes h, if_pos h]
  · rw [EntryTable.mark_no h, if_neg h]

theorem G_link (S : Finset ℕ) (m a k v r s : ℕ) :
    EntryTable.G S m 1 a k v r s = ∑ x ∈ Finset.Ioc a (a + k), ind S m x v r s := by
  unfold EntryTable.G
  rw [EntryTable.cnt_mark, sum_Ioc_shift]
  apply Finset.sum_congr rfl
  intro j _
  rw [mark_eq_ite]
  unfold ind
  congr 1
  apply propext
  unfold EntryTable.event
  constructor
  · rintro ⟨u, w, h1, h2, h3⟩
    refine ⟨u, w, h1, h2, ?_⟩
    have := h3 0 (by norm_num)
    rw [record_iff] at this
    simpa using this
  · rintro ⟨u, w, h1, h2, h3⟩
    refine ⟨u, w, h1, h2, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    rw [record_iff]
    simpa using h3

theorem F_link (S : Finset ℕ) (X v : ℕ) :
    EntryTable.F S X v = ∑ i ∈ Finset.range (2 * X),
      (if ∃ u w : ℕ, Rec S (i + 1) v u w then (1 : ℝ) else 0) := by
  unfold EntryTable.F
  rw [EntryTable.cnt_mark]
  apply Finset.sum_congr rfl
  intro i _
  rw [mark_eq_ite]
  unfold EntryTable.visit
  simp only [record_iff]

theorem F_nonneg (S : Finset ℕ) (X v : ℕ) : 0 ≤ EntryTable.F S X v := by
  rw [F_link]
  exact Finset.sum_nonneg (fun i _ => by split_ifs <;> norm_num)

theorem F_sum_le (S : Finset ℕ) (X : ℕ) : (∑ v ∈ S, EntryTable.F S X v) ≤ 2 * (X : ℝ) := by
  simp only [F_link]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ i ∈ Finset.range (2 * X), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact visit_sum_le S (i + 1)
    _ = 2 * (X : ℝ) := by simp

theorem disc_link (S : Finset ℕ) (X m a k : ℕ) :
    EntryTable.discrepancy S X m 1 a k = ∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
      |(∑ x ∈ Finset.Ioc a (a + k), ind S m x v r s)
        - (k : ℝ) * EntryTable.F S X v / (2 * (X : ℝ) * (m : ℝ) ^ 2)| := by
  unfold EntryTable.discrepancy EntryTable.row
  simp only [G_link, Nat.cast_one, one_mul, mul_one]

theorem rate_eq (m : ℕ) {z : ℝ} (hz : 0 < z) :
    EntryTable.rate m z = (m : ℝ) / Real.rpow z (1 / 9) := by
  unfold EntryTable.rate
  rw [Real.div_rpow (by positivity) hz.le]
  congr 1
  rw [show ((1 : ℝ) / 9) = ((9 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

theorem cube_one : EntryTable.cube 1 = 1 := by
  unfold EntryTable.cube; simp

theorem U_eq (n x : ℕ) : AnchorFusion.U n x = Tc^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, Tc_eq]
    rfl

theorem odds_eq (h x : ℕ) : AnchorFusion.MultiJoint.odds h x = oddw h x := by
  unfold AnchorFusion.MultiJoint.odds oddw
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [U_eq]
  rcases Nat.mod_two_eq_zero_or_one (Tc^[i] x) with e | e <;> simp [e]

theorem badw_iff (h l y : ℕ) : badw h l y ↔ 1 < AnchorFusion.MultiJoint.types h l y := by
  unfold badw AnchorFusion.MultiJoint.types AnchorFusion.MultiJoint.pair
  have : (fun i => lab h (y + i)) =
      (fun i => (AnchorFusion.U h (y + i), AnchorFusion.MultiJoint.odds h (y + i))) := by
    funext i
    rw [U_eq, odds_eq]
    rfl
  rw [this]

/-! ## Real estimates -/

theorem stage_bound {t X h : ℕ} {z : ℝ} (ht : 0 < t) (htX : 2 * t ≤ X)
    (hz : z = Real.log ((X : ℝ) / t)) (hh : (h : ℝ) ≤ z / 2) :
    (t : ℝ) * 2 ^ h * Real.sqrt z ≤ X := by
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hXr : (0 : ℝ) < X := by have : 0 < X := by omega
                               exact_mod_cast this
  have hXt : (0 : ℝ) < (X : ℝ) / t := by positivity
  have e : Real.exp z = (X : ℝ) / t := by rw [hz, Real.exp_log hXt]
  have hz0 : 0 ≤ z := by
    rw [hz]; apply Real.log_nonneg
    rw [le_div_iff₀ htr]
    have : (2 * t : ℝ) ≤ X := by exact_mod_cast htX
    linarith
  have hzX : z ≤ (X : ℝ) / t := by
    have := Real.log_le_sub_one_of_pos hXt
    rw [hz]; linarith
  have h2 : (2 : ℝ) ^ h ≤ Real.exp (z / 2) := by
    have e1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    calc (2 : ℝ) ^ h ≤ (Real.exp 1) ^ h := by gcongr
      _ = Real.exp (h * 1) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp (z / 2) := by rw [mul_one]; exact Real.exp_le_exp.mpr hh
  have hsq : (Real.exp (z / 2)) ^ 2 = (X : ℝ) / t := by
    rw [← Real.exp_nat_mul, ← e]; congr 1; push_cast; ring
  have hA : 0 ≤ (t : ℝ) * 2 ^ h * Real.sqrt z := by positivity
  have hsz : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz0
  have key : ((t : ℝ) * 2 ^ h * Real.sqrt z) ^ 2 ≤ (X : ℝ) ^ 2 := by
    have p1 : ((2 : ℝ) ^ h) ^ 2 ≤ (X : ℝ) / t := by
      rw [← hsq]; gcongr
    calc ((t : ℝ) * 2 ^ h * Real.sqrt z) ^ 2 = (t : ℝ) ^ 2 * ((2 : ℝ) ^ h) ^ 2 * z := by
          rw [mul_pow, mul_pow, hsz]
      _ ≤ (t : ℝ) ^ 2 * ((X : ℝ) / t) * ((X : ℝ) / t) := by gcongr
      _ = (X : ℝ) ^ 2 := by field_simp
  nlinarith

theorem cell_len_bound {L X t : ℕ} {z : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hz : z = Real.log ((X : ℝ) / t)) (hX : 0 < X) (hz4 : 4 ≤ z)
    (hlog : Real.log L < Real.sqrt z) : (L : ℝ) * Real.sqrt z ≤ X := by
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hXt : (0 : ℝ) < (X : ℝ) / t := by positivity
  have e : Real.exp z = (X : ℝ) / t := by rw [hz, Real.exp_log hXt]
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : (L : ℝ) < Real.exp (Real.sqrt z) := (Real.log_lt_iff_lt_exp hLr).mp hlog
  have h2 : Real.sqrt z ≤ Real.exp (Real.sqrt z) := by
    have := Real.add_one_le_exp (Real.sqrt z); linarith
  have h4 : 2 ≤ Real.sqrt z := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hz4
  have h5 : 2 * Real.sqrt z ≤ z := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ z by linarith)
    nlinarith
  have h6 : (X : ℝ) / t ≤ X := div_le_self hXr.le htr
  have hs0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg z
  calc (L : ℝ) * Real.sqrt z ≤ Real.exp (Real.sqrt z) * Real.exp (Real.sqrt z) := by
        apply mul_le_mul h1.le h2 hs0 (Real.exp_pos _).le
    _ = Real.exp (2 * Real.sqrt z) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp z := Real.exp_le_exp.mpr h5
    _ ≤ X := by rw [e]; exact h6

/-! ## Main bound -/

theorem count_arith (nb n1 sh P X B lg lg2 q : ℝ) (hq : q ≤ 2 * X / P) (hP : 0 < P) (hlg0 : 0 ≤ lg)
    (hPX : P ≤ X) (hsh : 0 ≤ sh) (hn1 : 0 ≤ n1) (hB : 0 ≤ B) (hlg : 0 ≤ 1 + lg)
    (hper : nb ≤ (q + 1) * n1) (hw : n1 * sh ≤ B * P * (1 + lg2)) (hlg2 : lg2 ≤ 1 + lg)
    (hq0 : 0 ≤ q) : nb * sh ≤ 6 * B * X * (1 + lg) := by
  have hqP : q * P ≤ 2 * X := by
    have := mul_le_mul_of_nonneg_right hq hP.le
    rwa [div_mul_cancel₀ _ hP.ne'] at this
  have s1 : nb * sh ≤ (q + 1) * (n1 * sh) := by
    have := mul_le_mul_of_nonneg_right hper hsh
    linarith
  have s2 : (q + 1) * (n1 * sh) ≤ (q + 1) * (B * P * (1 + lg2)) :=
    mul_le_mul_of_nonneg_left hw (by linarith)
  have s3 : B * P * (1 + lg2) ≤ B * P * (2 * (1 + lg)) := by
    have : 0 ≤ B * P := by positivity
    apply mul_le_mul_of_nonneg_left _ this
    have : (0:ℝ) ≤ lg := hlg0
    linarith
  have s4 : (q + 1) * (B * P * (2 * (1 + lg))) = 2 * (B * (1 + lg)) * (q * P + P) := by ring
  have s5 : 2 * (B * (1 + lg)) * (q * P + P) ≤ 2 * (B * (1 + lg)) * (3 * X) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have s6 : (q + 1) * (B * P * (1 + lg2)) ≤ (q + 1) * (B * P * (2 * (1 + lg))) :=
    mul_le_mul_of_nonneg_left s3 (by linarith)
  nlinarith

theorem final_arith (E Ecell Esing X C1 B T1 T2 u nb tb L : ℝ)
    (hE : E ≤ Ecell + Esing) (hcell : Ecell ≤ 2 * (tb + L + nb))
    (hsing : Esing ≤ C1 * (X * T1) + C1 * (X * u)) (h1 : tb ≤ X * u) (h2 : L ≤ X * u)
    (h3 : nb ≤ 12 * (B * (X * T2))) (h4 : X * u ≤ X * T2) (hC1 : 0 < C1) (hB : 0 < B)
    (hX1 : 0 ≤ X * T1) (hX2 : 0 ≤ X * T2) :
    E ≤ (8 + C1 + 24 * B) * X * (T1 + T2) := by
  have c1 : C1 * (X * u) ≤ C1 * (X * T2) := mul_le_mul_of_nonneg_left h4 hC1.le
  have c2 : 0 ≤ B * (X * T1) := by positivity
  have goal_eq : (8 + C1 + 24 * B) * X * (T1 + T2) =
      8 * (X * T1) + 8 * (X * T2) + C1 * (X * T1) + C1 * (X * T2)
        + 24 * (B * (X * T1)) + 24 * (B * (X * T2)) := by ring
  rw [goal_eq]
  linarith


theorem main_bound : ∃ C : ℝ, 0 < C ∧ ∀ (X t m L b : ℕ) (p : ℕ → ℕ) (S : Finset ℕ),
    0 < t → 2 * t ≤ X → 0 < m → 0 < L → p b ≤ 2 * X →
    (∀ j : ℕ, j < b → p j < p (j + 1) ∧ p (j + 1) ≤ p j + L) → S ⊆ Finset.Icc 1 t →
    (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
      |(∑ j ∈ Finset.range b, cellv S m (p j) (p (j + 1)) v r s)
        - ((p b - p 0 : ℕ) : ℝ) * EntryTable.F S X v / (2 * (X : ℝ) * (m : ℝ) ^ 2)|) ≤
      C * X * ((m : ℝ) / Real.rpow (Real.log ((X : ℝ) / t)) (1 / 9)
        + (1 + Real.log L) / Real.sqrt (Real.log ((X : ℝ) / t))) := by
  obtain ⟨C1, hC1, H1⟩ := EntryTable.improved EntryTable.separate
  obtain ⟨A, B, hA, hB, H2⟩ := AnchorFusion.MultiJoint.direct
  refine ⟨8 + C1 + 24 * B, by positivity, ?_⟩
  intro X t m L b p S ht htX hm hL hpb hp hS
  set z := Real.log ((X : ℝ) / t) with hz
  have hX : 0 < X := by omega
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have htr : (0 : ℝ) < t := by exact_mod_cast ht
  have hXt : (2 : ℝ) ≤ (X : ℝ) / t := by
    rw [le_div_iff₀ htr]
    have : (2 * t : ℝ) ≤ X := by exact_mod_cast htX
    linarith
  have hz0 : 0 < z := Real.log_pos (by linarith)
  have crude := crude_bound S p (EntryTable.F S X) hm hX hp hpb (F_nonneg S X) (F_sum_le S X)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hLr
  have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
  have hr9 : 0 < Real.rpow z (1 / 9) := Real.rpow_pos_of_pos hz0 _
  set T1 := (m : ℝ) / Real.rpow z (1 / 9) with hT1
  set T2 := (1 + Real.log L) / Real.sqrt z with hT2
  have hT1n : 0 ≤ T1 := by positivity
  have hT2n : 0 ≤ T2 := by positivity
  have hC : 0 < 8 + C1 + 24 * B := by positivity
  by_cases hcase : 4 ≤ z ∧ Real.log L < Real.sqrt z
  · obtain ⟨hz4, hLz⟩ := hcase
    set h := ⌊z / 2⌋₊ with hhdef
    have hh1 : (h : ℝ) ≤ z / 2 := Nat.floor_le (by positivity)
    have hh2 : z / 2 < (h : ℝ) + 1 := Nat.lt_floor_add_one _
    have hh4 : z / 4 ≤ (h : ℝ) := by linarith
    have hsh : Real.sqrt z / 2 ≤ Real.sqrt h := by
      have e : Real.sqrt z / 2 = Real.sqrt (z / 4) := by
        rw [Real.sqrt_div' z (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [e]
      exact Real.sqrt_le_sqrt hh4
    have key1 := stage_bound ht htX hz hh1
    have key2 := cell_len_bound hL ht hz hX hz4 hLz
    have h4 : 2 ≤ Real.sqrt z := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hz4
    have key3 : (2 : ℝ) ^ h ≤ X := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hp2 : (0 : ℝ) < 2 ^ h := by positivity
      have a1 : (2 : ℝ) ^ h ≤ t * 2 ^ h := by nlinarith
      have a2 : (t : ℝ) * 2 ^ h ≤ t * 2 ^ h * Real.sqrt z :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      linarith
    -- singleton table
    have hmono : ∀ j, j < b → p j ≤ p (j + 1) := fun j hj => (hp j hj).1.le
    have hle := (sum_cells (fun _ => (0 : ℝ)) p b hmono).2
    have hsing := H1 X t m 1 (p 0) (p b - p 0) S ht htX hm one_pos (by omega) hS z hz
    rw [disc_link, rate_eq m hz0, cube_one, Nat.add_sub_cancel' hle] at hsing
    -- cells
    have hSt : ∀ s ∈ S, s ≤ t := fun s hs => (Finset.mem_Icc.mp (hS hs)).2
    have hcells := cells_total S (t := t) (m := m) (h := h) (L := L) (X := X) p hSt hL hp hpb
    -- windows
    have hw := (H2 h (2 * L) (by omega)).1
    have hfil : (Finset.range (2 ^ h)).filter (fun x => 1 < AnchorFusion.MultiJoint.types h (2 * L) x)
        = (Finset.range (2 ^ h)).filter (fun y => badw h (2 * L) y) := by
      apply Finset.filter_congr
      intro y _
      exact (badw_iff h (2 * L) y).symm
    rw [hfil] at hw
    have hper := periodic_count (P := fun y => badw h (2 * L) y) (N := 2 ^ h) (by positivity)
      (badw_period h (2 * L)) (2 * X)
    set nb := (((Finset.range (2 * X)).filter (fun y => badw h (2 * L) y)).card : ℝ) with hnb
    set n1 := (((Finset.range (2 ^ h)).filter (fun y => badw h (2 * L) y)).card : ℝ) with hn1
    have hdiv : (((2 * X) / 2 ^ h : ℕ) : ℝ) ≤ (2 * (X : ℝ)) / 2 ^ h := by
      have := Nat.cast_div_le (m := 2 * X) (n := 2 ^ h) (α := ℝ)
      push_cast at this
      exact this
    have hper' : nb ≤ ((2 * (X : ℝ)) / 2 ^ h + 1) * n1 := by
      have : nb ≤ ((((2 * X) / 2 ^ h : ℕ) : ℝ) + 1) * n1 := by
        rw [hnb, hn1]; exact_mod_cast hper
      have hn10 : 0 ≤ n1 := by positivity
      nlinarith
    have hlog2 : Real.log ((2 * L : ℕ) : ℝ) ≤ 1 + Real.log L := by
      push_cast
      rw [Real.log_mul (by norm_num) (by linarith)]
      have := Real.log_two_lt_d9
      linarith
    have hshpos : 0 < Real.sqrt h := by linarith
    have hp2 : (0 : ℝ) < 2 ^ h := by positivity
    have hnbB : nb * Real.sqrt h ≤ 6 * B * X * (1 + Real.log L) := by
      have hq0 : (0 : ℝ) ≤ (((2 * X) / 2 ^ h : ℕ) : ℝ) := by positivity
      have hper'' : nb ≤ ((((2 * X) / 2 ^ h : ℕ) : ℝ) + 1) * n1 := by
        rw [hnb, hn1]; exact_mod_cast hper
      have hw2 : n1 * Real.sqrt h ≤ B * 2 ^ h * (1 + Real.log ((2 * L : ℕ) : ℝ)) := by
        rw [hn1]; exact hw
      exact count_arith nb n1 (Real.sqrt h) (2 ^ h) X B (Real.log L)
        (Real.log ((2 * L : ℕ) : ℝ)) _ hdiv hp2 hlogL key3 hshpos.le (by positivity) hB.le
        (by linarith) hper'' hw2 hlog2 hq0
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 / Real.sqrt z := ⟨_, rfl⟩
    have hu0 : 0 < u := by rw [hu]; positivity
    have hsu : Real.sqrt z * u = 1 := by rw [hu]; field_simp
    have b1 : (t : ℝ) * 2 ^ h ≤ X * u := by
      have := mul_le_mul_of_nonneg_right key1 hu0.le
      rw [mul_assoc, hsu, mul_one] at this
      exact this
    have b2 : (L : ℝ) ≤ X * u := by
      have := mul_le_mul_of_nonneg_right key2 hu0.le
      rw [mul_assoc, hsu, mul_one] at this
      exact this
    have nb0 : 0 ≤ nb := by rw [hnb]; positivity
    have hT2u : T2 = (1 + Real.log L) * u := by rw [hT2, hu]; ring
    have b3 : nb ≤ 12 * (B * (X * T2)) := by
      have r1 : nb * (Real.sqrt z / 2) ≤ nb * Real.sqrt h := mul_le_mul_of_nonneg_left hsh nb0
      have r2 : nb * Real.sqrt z ≤ 12 * B * X * (1 + Real.log L) := by linarith
      have := mul_le_mul_of_nonneg_right r2 hu0.le
      rw [mul_assoc, hsu, mul_one] at this
      rw [hT2u]
      linarith
    have b4 : X * u ≤ X * T2 := by
      rw [hT2u]
      have : u ≤ (1 + Real.log L) * u := le_mul_of_one_le_left hu0.le (by linarith)
      exact mul_le_mul_of_nonneg_left this hXr.le
    have hsing' : (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
        |(∑ x ∈ Finset.Ioc (p 0) (p b), ind S m x v r s)
          - ((p b - p 0 : ℕ) : ℝ) * EntryTable.F S X v / (2 * (X : ℝ) * (m : ℝ) ^ 2)|)
        ≤ C1 * (X * T1) + C1 * (X * u) := by
      have e : C1 * ↑X * ((m : ℝ) / Real.rpow z (1 / 9) + 1 / Real.sqrt z)
          = C1 * (X * T1) + C1 * (X * u) := by rw [hT1, hu]; ring
      rw [← e]; exact hsing
    have tri : (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
        |(∑ j ∈ Finset.range b, cellv S m (p j) (p (j + 1)) v r s)
          - ((p b - p 0 : ℕ) : ℝ) * EntryTable.F S X v / (2 * (X : ℝ) * (m : ℝ) ^ 2)|) ≤
        (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          |(∑ j ∈ Finset.range b, cellv S m (p j) (p (j + 1)) v r s)
            - ∑ x ∈ Finset.Ioc (p 0) (p b), ind S m x v r s|) +
        (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
          |(∑ x ∈ Finset.Ioc (p 0) (p b), ind S m x v r s)
            - ((p b - p 0 : ℕ) : ℝ) * EntryTable.F S X v / (2 * (X : ℝ) * (m : ℝ) ^ 2)|) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro v _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro r _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro s _
      exact abs_sub_le _ _ _
    have hcells' := hcells
    push_cast at hcells'
    exact final_arith _ _ _ X C1 B T1 T2 u nb _ L tri hcells' hsing' b1 b2 b3 b4 hC1 hB
      (by positivity) (by positivity)
  · -- crude case
    have hhalf : (1 : ℝ) / 2 ≤ T2 := by
      rw [hT2, le_div_iff₀ hsz]
      rcases not_and_or.mp hcase with h1 | h1
      · push_neg at h1
        have : Real.sqrt z < 2 := by
          rw [show (2 : ℝ) = Real.sqrt 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_lt_sqrt hz0.le h1
        linarith
      · push_neg at h1
        linarith
    have : 4 * (X : ℝ) ≤ (8 + C1 + 24 * B) * X * (T1 + T2) := by
      have a : (8 + C1 + 24 * B) * X * (T1 + T2) ≥ 8 * X * (1 / 2) := by
        have : (8 : ℝ) * X ≤ (8 + C1 + 24 * B) * X := by nlinarith
        have : (1 : ℝ) / 2 ≤ T1 + T2 := by linarith
        have h8 : (0 : ℝ) ≤ 8 * X := by positivity
        calc (8 : ℝ) * X * (1 / 2) ≤ (8 + C1 + 24 * B) * X * (1 / 2) := by nlinarith
          _ ≤ (8 + C1 + 24 * B) * X * (T1 + T2) := by
            apply mul_le_mul_of_nonneg_left this; positivity
      linarith
    linarith

end BasinCellsProof

theorem Conjectures.Collatz.BasinVariableCells : (by
  classical
  exact (let T : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2; let R : Finset ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun S x v u w => v ∈ S ∧ T^[u] x = v ∧ (∀ j : ℕ, j < u → T^[j] x ∉ S) ∧ w = (Finset.range u).sum (fun i => T^[i] x % 2); let cnt : ℕ → (ℕ → Prop) → ℝ := fun n p => ((@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card : ℝ); 
    ∃ C : ℝ, 0 < C ∧ ∀ (X t m L b : ℕ) (p : ℕ → ℕ) (S : Finset ℕ),
      0 < t → 2*t ≤ X → 0 < m → 0 < L → p b ≤ 2*X →
      (∀ j : ℕ, j < b → p j < p (j+1) ∧ p (j+1) ≤ p j + L) → S ⊆ Finset.Icc 1 t →
      let z := Real.log ((X : ℝ) / t);
      let F : ℕ → ℝ := fun v => cnt (2*X) (fun i => ∃ u w : ℕ, R S (i+1) v u w);
      let G : ℕ → ℕ → ℕ → ℝ := fun v r s =>
        ∑ j ∈ Finset.range b, if (∃ u w : ℕ, u % m = r ∧ w % m = s ∧
          ∀ x ∈ Finset.Ioc (p j) (p (j+1)), R S x v u w)
          then ((p (j+1) - p j : ℕ) : ℝ) else 0;
      (∑ v ∈ S, ∑ r ∈ Finset.range m, ∑ s ∈ Finset.range m,
        |G v r s - ((p b - p 0 : ℕ) : ℝ) * F v / (2 * (X : ℝ) * (m : ℝ)^2)|) ≤
        C * X * ((m : ℝ) / Real.rpow z (1/9) + (1 + Real.log L) / Real.sqrt z))) := by
  intro T R cnt
  obtain ⟨C, hC, H⟩ := BasinCellsProof.main_bound
  refine ⟨C, hC, ?_⟩
  intro X t m L b p S ht htX hm hL hpb hp hS z F G
  exact H X t m L b p S ht htX hm hL hpb hp hS
