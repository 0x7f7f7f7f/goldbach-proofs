import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Conjectures.TriangleLogSaving.Er04.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Finset.Max

/-!
The cutoff is defined by counting, as in the problem. The unique large
prime argument and the spacing by simultaneous divisibility follow the
approach of the verified EP02 in this repository (Apache-2.0). We need
the whole progression, with its residue restrictions, for each colour.
-/
namespace ER4
open Finset Filter

abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ)
abbrev Tag := ℕ × ℕ
abbrev Colour := Finset ℕ × Finset ℕ

def cut (n : ℕ) : ℕ := ((Icc 1 n).filter fun j => j^16 ≤ n).card

def small (n a : ℕ) := (Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ a

def label (x : Tag) : Finset ℕ := {1,x.1,x.2}
def den (x : Tag) := x.1 * x.2
def col (n : ℕ) (e : Edge) : Colour := (small n e.1.1,small n e.1.2)
def point (e : Edge) := e.1.1 * e.2.1

theorem cut_iff {k n : ℕ} : k ≤ cut n ↔ k^16 ≤ n := by
  constructor
  · intro hk
    by_contra! hh
    have hpos : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hh)
    have hs : (Icc 1 n).filter (fun j => j^16 ≤ n) ⊆ Ico 1 k := by
      intro j hj
      obtain ⟨h1,h2⟩ := mem_filter.mp hj
      refine mem_Ico.mpr ⟨(mem_Icc.mp h1).1, ?_⟩
      by_contra! h
      exact hh.not_ge ((Nat.pow_le_pow_left h 16).trans h2)
    have hl := card_le_card hs
    rw [Nat.card_Ico] at hl
    unfold cut at hk
    omega
  · intro hh
    have hkn : k ≤ n := (Nat.le_self_pow (by decide : 16 ≠ 0) k).trans hh
    have hs : Icc 1 k ⊆ (Icc 1 n).filter (fun j => j^16 ≤ n) := by
      intro j hj
      obtain ⟨h1,h2⟩ := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans hkn⟩,
        (Nat.pow_le_pow_left h2 16).trans hh⟩
    simpa [cut, Nat.card_Icc] using card_le_card hs

theorem cut_pow (n : ℕ) : cut n ^ 16 ≤ n := cut_iff.mp le_rfl

theorem below_next (n : ℕ) : n < (cut n + 1)^16 :=
  lt_of_not_ge (fun h => (Nat.not_succ_le_self _) (cut_iff.mpr h))

theorem cut_tendsto : Tendsto cut atTop atTop := by
  apply tendsto_atTop.2
  intro k
  exact (eventually_ge_atTop (k^16)).mono fun _ h => cut_iff.mpr h

theorem mem_small {j n a : ℕ} : j ∈ small n a ↔ 1 ≤ j ∧ j ≤ cut n ∧ j ∣ a := by
  rw [small, mem_filter, mem_Icc, cut_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,
    (Nat.le_self_pow (by decide : 16 ≠ 0) j).trans h.2.1⟩,h.2⟩⟩

theorem tag_info {n a : ℕ} {x : Tag} (hu : x.1.Prime) (hv : x.2.Prime)
    (hlt : x.1 < x.2) (hs : small n a = label x) :
    x ∈ pairs (cut n) := by
  have h1 := mem_small.mp (show x.1 ∈ small n a by rw [hs]; simp [label])
  have h2 := mem_small.mp (show x.2 ∈ small n a by rw [hs]; simp [label])
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hu.two_le,h1.2.1⟩,
    mem_Icc.mpr ⟨hv.two_le,h2.2.1⟩⟩,hu,hv,hlt,?_⟩
  have hd := ((Nat.coprime_primes hu hv).mpr hlt.ne).mul_dvd_of_dvd_of_dvd h1.2.2 h2.2.2
  have ht : x.2 < x.1 * x.2 := by
    simpa using Nat.mul_lt_mul_of_pos_right hu.one_lt hv.pos
  by_contra! hle
  have hm := mem_small.mpr ⟨by omega,hle,hd⟩
  rw [hs] at hm
  simp only [label,mem_insert,mem_singleton] at hm
  omega

theorem tag_from {n a : ℕ}
    (h : ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ small n a = {1,u,v}) :
    ∃ x ∈ pairs (cut n), small n a = label x := by
  obtain ⟨u,v,hu,hv,hlt,hs⟩ := h
  exact ⟨(u,v),tag_info (x := (u,v)) hu hv hlt hs,hs⟩

theorem den_pos {x : Tag} {T : ℕ} (hx : x ∈ pairs T) : 0 < den x :=
  Nat.lt_of_le_of_lt (Nat.zero_le T) (mem_filter.mp hx).2.2.2.2

theorem den_le {x : Tag} {T : ℕ} (hx : x ∈ pairs T) : den x ≤ T^2 := by
  obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hx).1
  rw [pow_two]
  exact Nat.mul_le_mul (mem_Icc.mp h1).2 (mem_Icc.mp h2).2

theorem den_dvd {x : Tag} {T : ℕ} (hx : x ∈ pairs T) :
    den x ∣ (label x).lcm id := by
  obtain ⟨hu,hv,hlt,_⟩ := (mem_filter.mp hx).2
  apply ((Nat.coprime_primes hu hv).mpr hlt.ne).mul_dvd_of_dvd_of_dvd
  · exact dvd_lcm (f := id) (show x.1 ∈ label x by simp [label])
  · exact dvd_lcm (f := id) (show x.2 ∈ label x by simp [label])

theorem large_unique (n a b p q : ℕ) (h : a*p = b*q) (hp : p.Prime) (hq : q.Prime)
    (h1 : 0 < a*p) (h2 : a*p ≤ n) (h3 : n < p^2) (h4 : n < q^2) :
    a = b ∧ p = q := by
  have he : p = q := by
    by_contra hn
    have hdiv : p ∣ b := (hp.dvd_mul.mp (show p ∣ b*q by rw [← h]; exact dvd_mul_left _ _)).resolve_right
      (fun h' => hn ((Nat.prime_dvd_prime_iff_eq hp hq).mp h'))
    have hb : 0 < b := by
      by_contra! h0
      rw [h,Nat.eq_zero_of_le_zero h0,Nat.zero_mul] at h1
      omega
    have hpq := (Nat.mul_le_mul_right q (Nat.le_of_dvd hb hdiv)).trans (h.ge.trans h2)
    rcases le_total p q with hle|hle <;> nlinarith
  subst q
  exact ⟨Nat.eq_of_mul_eq_mul_right hp.pos h,rfl⟩

def tags (T : ℕ) : Finset Tag := insert (1,1) (pairs T)

noncomputable def band (T : ℕ) (α : ℝ) : Finset Tag :=
  (pairs T).filter fun x => (x.1 : ℝ) * x.2 ≤ (T : ℝ) ^ (1 + α)

noncomputable def extras (T : ℕ) (α : ℝ) : Finset ℕ :=
  (Icc 2 (T^2)).filter fun p => p.Prime ∧
    ((T < p ∧ (p : ℝ) ≤ (T : ℝ) ^ (1 + α)) ∨
     (T < p^2 ∧ (p : ℝ)^2 ≤ (T : ℝ) ^ (1 + α)))

noncomputable def events (T : ℕ) (α : ℝ) : Finset (Tag × ℕ) :=
  (band T α ×ˢ {1}) ∪ (tags T ×ˢ extras T α)

def Stable (n : ℕ) (α : ℝ) (a : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ (cut n : ℝ) ^ (1 + α) → d ∣ a → d ∈ small n a

theorem tag_neutral (T : ℕ) : ((1,1) : Tag) ∈ tags T := mem_insert_self _ _

theorem tag_mem {T : ℕ} {x : Tag} (h : x ∈ pairs T) : x ∈ tags T :=
  mem_insert_of_mem h

theorem label_neutral : label (1,1) = {1} := by simp [label]

theorem tag_pos {x : Tag} {T : ℕ} (hx : x ∈ tags T) : 0 < den x := by
  rcases mem_insert.mp hx with rfl | hp
  · exact Nat.one_pos
  · exact den_pos hp

theorem tag_le {x : Tag} {T : ℕ} (ht : 1 ≤ T) (hx : x ∈ tags T) : den x ≤ T^2 := by
  rcases mem_insert.mp hx with rfl | hp
  · change 1 ≤ T^2
    exact one_le_pow₀ ht
  · exact den_le hp

theorem tag_dvd {x : Tag} {T : ℕ} (hx : x ∈ tags T) :
    den x ∣ (label x).lcm id := by
  rcases mem_insert.mp hx with rfl | hp
  · exact one_dvd _
  · exact den_dvd hp

theorem den_divides {n a : ℕ} {x : Tag}
    (hx : x ∈ tags (cut n)) (h : small n a = label x) : den x ∣ a := by
  apply (tag_dvd hx).trans
  rw [← h]
  exact lcm_dvd fun _ hd => (mem_small.mp hd).2.2


structure Fit (n : ℕ) (e : Edge) : Prop where
  a : 0 < e.1.1
  b : 0 < e.1.2
  sum : e.1.1 * e.2.1 + e.1.2 * e.2.2 = n
  p : e.2.1.Prime
  q : e.2.2.Prime
  hp : n < e.2.1^2
  hq : n < e.2.2^2
  left : ∃ x ∈ tags (cut n), small n e.1.1 = label x
  right : ∃ y ∈ tags (cut n), small n e.1.2 = label y
  cop : Nat.Coprime n ((small n e.1.1).lcm id * (small n e.1.2).lcm id)

theorem point_injective {n : ℕ} {F : Finset Edge} (hF : ∀ e ∈ F, Fit n e) :
    Set.InjOn point (↑F : Set Edge) := by
  intro e he f hf h
  have r := hF e he
  have s := hF f hf
  change e.1.1 * e.2.1 = f.1.1 * f.2.1 at h
  have re := r.sum
  have sf := s.sum
  obtain ⟨ha,hp⟩ := large_unique n _ _ _ _ h r.p s.p
    (Nat.mul_pos r.a r.p.pos) (by omega) r.hp s.hp
  have h' : e.1.2 * e.2.2 = f.1.2 * f.2.2 := by omega
  obtain ⟨hb,hq⟩ := large_unique n _ _ _ _ h' r.q s.q
    (Nat.mul_pos r.b r.q.pos) (by omega) r.hq s.hq
  exact Prod.ext (Prod.ext ha hb) (Prod.ext hp hq)

theorem log_comparison (n : ℕ) (hn : 4 ≤ n) (hT : 2 ≤ cut n)
    (hlog : 1 ≤ Real.log (cut n)) : 1 + Real.log n ≤ 40 * Real.log (cut n) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : 1 ≤ (cut n : ℝ) := by exact_mod_cast (show 1 ≤ cut n by omega)
  have hx : (n : ℝ) ≤ ((cut n : ℝ) + 1)^16 := by exact_mod_cast (below_next n).le
  have hr : (cut n : ℝ) + 1 ≤ (cut n : ℝ)^2 := by
    have hl : (2 : ℝ) ≤ cut n := by exact_mod_cast hT
    nlinarith
  have h := Real.log_le_log hn' (hx.trans (pow_le_pow_left₀ (by positivity) hr 16))
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith

end ER4
