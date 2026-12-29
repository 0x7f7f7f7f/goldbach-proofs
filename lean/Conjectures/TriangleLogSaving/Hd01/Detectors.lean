import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Conjectures.TriangleLogSaving.Hd01.Signals
import Conjectures.TriangleLogSaving.Hd01.Admissible
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Conjectures.TriangleLogSaving.Hd01.PrimeBands

-- SWCut
section
open Finset

noncomputable section

namespace HD01.SW

def f (n C t : ℕ) : ℝ :=
  ∑ j ∈ C.divisors.filter (fun j => (j*t)^16 ≤ n), (ArithmeticFunction.moebius j : ℝ)

def cut (b d C t : ℕ) : ℤ :=
  ∑ j ∈ C.divisors.filter (fun j => 20*(j*t) ≤ b*d), ArithmeticFunction.moebius j

def bit (b d p t : ℕ) : ℤ := if 20*(p*t) ≤ b*d then 1 else 0

private theorem first_multiple {b d p t j : ℕ} (ht : d < 2*t) (hp : b < 20*p)
    (hj : 0 < j) (h : p ∣ j) (hc : 20*(j*t) ≤ b*d) : j = p := by
  obtain ⟨a,rfl⟩ := h
  have ha : 0 < a := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hj
  have hu : a < 2 := by
    by_contra! h2
    have h3 := ht.trans_le (Nat.mul_le_mul_right t h2)
    have h4 := Nat.mul_lt_mul_of_pos_left h3 (show 0 < 20*p by omega)
    have h5 := Nat.mul_le_mul_right d hp.le
    rw [Nat.mul_assoc 20 p (a*t), ← Nat.mul_assoc p a t] at h4
    exact (h5.trans_lt h4).not_ge hc
  rw [show a=1 by omega,mul_one]

theorem cut_mul {b d C t p : ℕ} (hC : 0 < C) (ht : d < 2*t)
    (hp : p.Prime) (hb : b < 20*p) (hne : 20*(p*t) ≤ b*d → ¬ p ∣ C) :
    cut b d (p*C) t = cut b d C t - bit b d p t := by
  let S := C.divisors.filter (fun j => 20*(j*t) ≤ b*d)
  let T := (p*C).divisors.filter (fun j => 20*(j*t) ≤ b*d)
  have hf (j : ℕ) : j ∈ T ↔ j ∈ S ∨ j = p ∧ 20*(p*t) ≤ b*d := by
    constructor
    · intro h
      obtain ⟨hmem,hcut⟩ := mem_filter.mp h
      by_cases hdiv : p ∣ j
      · have eq := first_multiple ht hb (Nat.pos_of_mem_divisors hmem) hdiv hcut
        exact Or.inr ⟨eq,eq ▸ hcut⟩
      · have hcop := (hp.coprime_iff_not_dvd.mpr hdiv).symm
        have hC' := hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mem_divisors hmem)
        exact Or.inl (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hC',hC.ne'⟩,hcut⟩)
    · rintro (h|⟨rfl,h⟩)
      · obtain ⟨hmem,hcut⟩ := mem_filter.mp h
        have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors hmem) p
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,(Nat.mul_pos hp.pos hC).ne'⟩,hcut⟩
      · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨dvd_mul_right _ _,(Nat.mul_pos hp.pos hC).ne'⟩,h⟩
  change (∑ j ∈ T, ArithmeticFunction.moebius j) =
    (∑ j ∈ S, ArithmeticFunction.moebius j) - bit b d p t
  by_cases h : 20*(p*t) ≤ b*d
  · have he : T = insert p S := by ext j; simp only [hf, h, and_true, mem_insert, or_comm]
    have hn : p ∉ S := fun hs => hne h (Nat.dvd_of_mem_divisors (mem_filter.mp hs).1)
    rw [he, sum_insert hn, ArithmeticFunction.moebius_apply_prime hp, bit, ite_eq_left h]
    omega
  · have he : T = S := by ext j; simp only [hf, h, and_false, or_false]
    rw [he, bit, ite_eq_right h, sub_zero]

theorem cut_large {R b d C t m : ℕ} (hC : 0 < C) (ht : d < 2*t)
    (hu : b+1 ≤ 25*R) (hm : m.Prime) (hmR : 4*R < m) :
    cut b d (m*C) t = cut b d C t := by
  have h : ¬ 20*(m*t) ≤ b*d := by
    have h1 := Nat.mul_lt_mul_of_pos_left ht (show 0 < b+1 by omega)
    have h2 := Nat.mul_le_mul_right t (show (b+1)*2 ≤ 20*m by omega)
    rw [← Nat.mul_assoc] at h1
    rw [Nat.mul_assoc 20 m t] at h2
    have h3 := Nat.mul_le_mul_right d (Nat.le_succ b)
    exact (h3.trans_lt (h1.trans_le h2)).not_ge
  rw [cut_mul hC ht hm (by omega) (fun e => (h e).elim),bit,ite_eq_right h,sub_zero]

end HD01.SW
end
end

-- WinProduct
section
open Finset
open scoped Classical
noncomputable section
namespace HD01.Win

variable {Y Z z R d b n₀ : ℕ} {D : Finset ℕ} {S : Finset (Cell Y Z z D)}
    {μ : Fin 4 → ℕ × ℕ → ℝ} {α ε c C : ℝ}

def g (b d r : ℕ) (e : Cell Y Z z D) : ℝ :=
  (SW.cut b d (r*e.topL) e.row : ℝ) * (SW.cut b d (r*e.topR) e.col : ℝ)

variable {p q u v : ℕ}

theorem actual_bit (hp : p ∈ sieve R b) (t : ℕ) :
    bit (rank (sieve R b) p) (idx R b d t) = (SW.bit b d p t : ℝ) := by
  simp only [bit, rank_le_iff hp, SW.bit, Int.cast_ite, Int.cast_one, Int.cast_zero]

private theorem two_cuts (hp : p ∈ sieve R b) (hq : q ∈ sieve R b) (hpq : p ≠ q)
    {L t : ℕ} (hL : 0 < L) (ht : d < 2*t) (h1 : ¬p ∣ L) (h2 : ¬q ∣ L) :
    SW.cut b d (p*q*L) t = SW.cut b d L t - SW.bit b d q t - SW.bit b d p t := by
  obtain ⟨sp, _, _, bp⟩ := mem_sieve.mp hp
  obtain ⟨sq, _, _, bq⟩ := mem_sieve.mp hq
  have hn : ¬p ∣ q*L := by
    intro h
    rcases sp.dvd_mul.mp h with hc | hc
    · exact hpq ((Nat.prime_dvd_prime_iff_eq sp sq).mp hc)
    · exact h1 hc
  rw [Nat.mul_assoc, SW.cut_mul (Nat.mul_pos sq.pos hL) ht sp bp (fun _ => hn),
    SW.cut_mul hL ht sq bq (fun _ => h2)]

/-- The symmetric cross term is an exact mixed difference at two
distinct admissible primes. -/
theorem mixed_eq (h : Ar.Good Y Z z R d b n₀ D S μ α ε c C)
    (hp : p ∈ sieve R b) (hq : q ∈ sieve R b) (hpq : p ≠ q)
    (e : Cell Y Z z D) (he : e ∈ S) :
    mixed (rank (sieve R b) p) (rank (sieve R b) q) (idx R b d e.row) (idx R b d e.col) =
      g b d (p*q) e - g b d p e - g b d q e + g b d 1 e := by
  obtain ⟨sp, pl, pu, bp⟩ := mem_sieve.mp hp
  obtain ⟨sq, ql, qu, bq⟩ := mem_sieve.mp hq
  obtain ⟨hpl, hpr⟩ := h.avoid e he p sp pl pu
  obtain ⟨hql, hqr⟩ := h.avoid e he q sq ql qu
  have hl := (h.thin.shape e.row e.rowcol.1).1
  have hr := (h.thin.shape e.col e.rowcol.2).1
  have hL : 0 < e.topL := by
    have := e.A.pkt.hpos
    unfold Cell.topL
    positivity
  have hR : 0 < e.topR := by
    have := e.B.pkt.hpos
    have hz : 0 < z := e.fr.zone
    unfold Cell.topR
    positivity
  simp only [mixed, actual_bit hp, actual_bit hq, g, one_mul,
    two_cuts hp hq hpq hL hl hpl hql, two_cuts hp hq hpq hR hr hpr hqr,
    SW.cut_mul hL hl sp bp (fun _ => hpl), SW.cut_mul hR hr sp bp (fun _ => hpr),
    SW.cut_mul hL hl sq bq (fun _ => hql), SW.cut_mul hR hr sq bq (fun _ => hqr),
    Int.cast_sub]
  ring

end HD01.Win
end
end

-- WinWeighted
section
open Finset
open scoped Classical
noncomputable section
namespace HD01.Win

variable {X : Type} {A B C D M : ℝ}

/-- Exact cancellation of a test depending on a single label. -/
theorem erase_label {β : Type} [DecidableEq β] (S : Finset X) (x : X → ℤ) (l : X → β)
    (h : ∀ a, (∑ e ∈ S, if l e = a then x e else 0) = 0) (f : β → ℝ) :
    (∑ e ∈ S, (x e : ℝ) * f (l e)) = 0 := by
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image l) (g := l)
    (fun e he => mem_image_of_mem l he)]
  refine sum_eq_zero fun a _ => ?_
  have hz : (∑ e ∈ S.filter (fun e => l e = a), (x e : ℝ)) = 0 := by
    rw [← Int.cast_sum, sum_filter, h a, Int.cast_zero]
  calc
    _ = ∑ e ∈ S.filter (fun e => l e = a), (x e : ℝ) * f a :=
      sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    _ = 0 := by rw [← sum_mul, hz, zero_mul]

theorem four_abs (hA : |A| ≤ M) (hB : |B| ≤ M)
    (hC : |C| ≤ M) (hD : |D| ≤ M) : |A - B - C + D| ≤ 4 * M := by
  rw [abs_le] at *
  constructor <;> linarith

theorem hit_bound (S : Finset X) (x : X → ℤ) (f g : X → ℕ) (M : ℝ)
    (h : ∀ u v, u < v → |∑ e ∈ S, (x e : ℝ) * mixed u v (f e) (g e)| ≤ 4 * M)
    {a : ℕ × ℕ} (ha : a.1 + 2 ≤ a.2) :
    |∑ e ∈ S, (x e : ℝ) * hit a (f e) (g e)| ≤ 16 * M := by
  simp only [expand_hit ha, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [show 16 * M = 4 * (4 * M) by ring]
  exact four_abs (h _ _ (by omega)) (h _ _ (by omega)) (h _ _ (by omega)) (h _ _ (by omega))

end HD01.Win
end
end

-- WinBack
section
open Finset
open scoped Classical
noncomputable section
namespace HD01.Win

variable {Y Z z R d b n₀ : ℕ} {D : Finset ℕ} {S : Finset (Cell Y Z z D)}
    {μ : Fin 4 → ℕ × ℕ → ℝ} {α ε c C : ℝ}

theorem boundary (S : Finset (Cell Y Z z D)) (x : Cell Y Z z D → ℤ)
    (hx : ∀ i t, (∑ e ∈ S, if Ar.lab i e = t then x e else 0) = 0) (R b d v : ℕ) :
    (∑ e ∈ S, (x e : ℝ) * mixed 0 v (idx R b d e.row) (idx R b d e.col)) = 0 := by
  have h0 (i : ℕ) : bit 0 i = 1 := by simp [bit]
  simp only [mixed, h0, one_mul, mul_one, mul_add, sum_add_distrib]
  let f (a : ℕ × ℕ) := bit v (idx R b d a.1)
  exact (congrArg₂ (· + ·) (erase_label S x (Ar.lab 1) (hx 1) f)
    (erase_label S x (Ar.lab 0) (hx 0) f)).trans (add_zero _)

theorem weighted_mixed (h : Ar.Good Y Z z R d b n₀ D S μ α ε c C)
    (x : Cell Y Z z D → ℤ)
    (hx : ∀ i t, (∑ e ∈ S, if Ar.lab i e = t then x e else 0) = 0)
    (M : ℝ) (hm : 0 ≤ M)
    (hmax : ∀ r : ℕ, 1 ≤ r → r ≤ (4*R)^2 → |∑ e ∈ S, (x e : ℝ) * g b d r e| ≤ M)
    (u v : ℕ) (huv : u < v) :
    |∑ e ∈ S, (x e : ℝ) * mixed u v (idx R b d e.row) (idx R b d e.col)| ≤ 4 * M := by
  by_cases hu : u = 0
  · rw [hu, boundary S x hx, abs_zero]
    positivity
  by_cases hv : v ≤ (sieve R b).card
  · obtain ⟨p, hp, rfl⟩ := of_rank (sieve R b) (Nat.pos_of_ne_zero hu) (huv.le.trans hv)
    obtain ⟨q, hq, rfl⟩ := of_rank (sieve R b) (by omega) hv
    have hpq : p ≠ q := fun he => huv.ne (congrArg (rank (sieve R b)) he)
    have eq :
        (∑ e ∈ S, (x e : ℝ) * mixed (rank (sieve R b) p) (rank (sieve R b) q)
          (idx R b d e.row) (idx R b d e.col)) =
        ∑ e ∈ S, (x e : ℝ) * (g b d (p*q) e - g b d p e - g b d q e + g b d 1 e) :=
      sum_congr rfl fun e he => congrArg _ (mixed_eq h hp hq hpq e he)
    rw [eq]
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    obtain ⟨sp, _, pu, _⟩ := mem_sieve.mp hp
    obtain ⟨sq, _, qu, _⟩ := mem_sieve.mp hq
    have h4 : 4*R ≤ (4*R)^2 := Nat.le_self_pow (by decide) _
    exact four_abs (hmax (p*q) (Nat.mul_pos sp.pos sq.pos) (by rw [pow_two]; exact Nat.mul_le_mul pu qu))
      (hmax _ sp.pos (pu.trans h4)) (hmax _ sq.pos (qu.trans h4)) (hmax _ le_rfl (by omega))
  · have hz (t : ℕ) : bit v (idx R b d t) = 0 :=
      ite_eq_right (fun hv' => hv (hv'.trans (idx_le _ _ _ _)))
    simp only [mixed, hz, mul_zero, zero_mul, add_zero, sum_const_zero, abs_zero]
    positivity

theorem back (h : Ar.Good Y Z z R d b n₀ D S μ α ε c C)
    (hR : 1 ≤ R) {a : ℕ × ℕ} (ha : a ∈ family R b) (x : Cell Y Z z D → ℤ)
    (hx : ∀ i t, (∑ e ∈ S, if Ar.lab i e = t then x e else 0) = 0) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ (4*R)^2 ∧
      |∑ e ∈ S, (x e : ℝ) * hit a (idx R b d e.row) (idx R b d e.col)| ≤
        16 * |∑ e ∈ S, (x e : ℝ) * g b d r e| := by
  let m (r : ℕ) := |∑ e ∈ S, (x e : ℝ) * g b d r e|
  have hp : 1 ≤ (4*R)^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨r, hr, hm⟩ := exists_max_image (Icc 1 ((4*R)^2)) m ⟨1, mem_Icc.mpr ⟨le_rfl, hp⟩⟩
  refine ⟨r, (mem_Icc.mp hr).1, (mem_Icc.mp hr).2, ?_⟩
  exact hit_bound S x (fun e => idx R b d e.row) (fun e => idx R b d e.col) (m r)
    (weighted_mixed h x hx _ (abs_nonneg _) (fun k h1 h2 => hm k (mem_Icc.mpr ⟨h1, h2⟩))) (gap ha)

end HD01.Win
end
end

-- WinMain
section
open Finset
open scoped Classical
noncomputable section
namespace HD01.Win

variable {Y Z z R d b n₀ : ℕ} {D : Finset ℕ} {S : Finset (Cell Y Z z D)}
    {μ : Fin 4 → ℕ × ℕ → ℝ} {α ε c C : ℝ}

theorem detectors (h : Ar.Good Y Z z R d b n₀ D S μ α ε c C)
    (hw : SW.Windows ε R) (he : 0 < ε) (hR : 1 ≤ R) :
    ∃ F : Finset (ℕ × ℕ), ∃ W : ℕ × ℕ → Cell Y Z z D → ℝ,
      F.card ≤ (4*R+2)^2 ∧
      (∀ a ∈ F, ∀ e ∈ S, W a e = 0 ∨ W a e = 1) ∧
      (∀ e ∈ S, ∑ a ∈ F, W a e ≤ 1) ∧
      (∀ a ∈ F, ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i ∧ ∀ f : Fin 4 → ℕ × ℕ,
        ∑ e ∈ S.filter (fun e => ∀ k ≠ j, Ar.lab k e = f k), W a e ≤
          2*C*α^2*S.card*∏ k ∈ univ.erase j, μ k (f k)) ∧
      (∀ f : Fin 4 → ℕ × ℕ,
        ∑ e ∈ S.filter (fun e => ∀ k ≠ (1 : Fin 4), Ar.lab k e = f k), (1 - ∑ a ∈ F, W a e) ≤
          C*α^2*S.card*∏ k ∈ univ.erase (1 : Fin 4), μ k (f k)) ∧
      ∀ a ∈ F, ∀ x : Cell Y Z z D → ℤ,
        (∀ i t, (∑ e ∈ S, if Ar.lab i e = t then x e else 0) = 0) →
        ∃ r : ℕ, 1 ≤ r ∧ r ≤ (4*R)^2 ∧
          |∑ e ∈ S, (x e : ℝ) * W a e| ≤ 16 * |∑ e ∈ S, (x e : ℝ) * g b d r e| := by
  refine ⟨family R b, test R b d, size R b, fun a _ e _ => binary a _ _, ?_,
    fun a _ i => local_test h hw he a i, missed h hw he, ?_⟩
  · intro e _
    simp only [test, total]
    split <;> norm_num
  · intro a ha x hx
    exact back h hR ha x hx

end HD01.Win
end
end
