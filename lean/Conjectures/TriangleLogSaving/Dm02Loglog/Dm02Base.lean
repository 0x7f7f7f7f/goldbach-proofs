import Mathlib

/-! DM02 的余类计数、最小公倍数与等幂和。 -/

open Finset
namespace DM02

def fibre (A : Finset ℕ) (d j : ℕ) := A.filter (fun m => m % d = j)

def Same (D : ℕ) (A B : Finset ℕ) : Prop :=
  ∀ d ∈ Icc 1 D, ∀ j ∈ range d, (fibre A d j).card = (fibre B d j).card

def Pair (D N : ℕ) (A B : Finset ℕ) : Prop :=
  A ⊆ Icc 0 N ∧ B ⊆ Icc 0 N ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Same D A B

def Target : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
    ∃ A B : Finset ℕ, Pair D (D^3) A B ∧ A.card = B.card ∧ (A.card : ℝ) ≤ (D : ℝ)^(2-ε)

variable {D N d q j s k : ℕ} {A B : Finset ℕ}

theorem Same.symm (h : Same D A B) : Same D B A := fun d hd j hj => (h d hd j hj).symm

theorem Same.mono (h : Same D A B) (hd : d ≤ D) : Same d A B :=
  fun m hm => h m (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, (mem_Icc.mp hm).2.trans hd⟩)

/-- 余类计数一致允许对任意函数同时求和。 -/
theorem Same.sum {R : Type*} [AddCommMonoid R] (h : Same D A B)
    (hd : d ∈ Icc 1 D) (f : ℕ → R) :
    (∑ a ∈ A, f (a % d)) = ∑ b ∈ B, f (b % d) := by
  have aux (S : Finset ℕ) :
      (∑ a ∈ S, f (a % d)) = ∑ r ∈ range d, (fibre S d r).card • f r := by
    rw [← sum_fiberwise_of_maps_to (s := S) (t := range d) (g := fun a => a % d)
        (fun _ _ => mem_range.mpr (Nat.mod_lt _ (mem_Icc.mp hd).1)) (fun a => f (a % d))]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_const]
    exact sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2
  rw [aux, aux]
  exact sum_congr rfl fun r hr => by rw [h d hd r hr]

theorem Same.card (h : Same D A B) (hD : 1 ≤ D) : A.card = B.card := by
  simpa using h.sum (mem_Icc.mpr ⟨le_rfl, hD⟩) (fun _ => (1 : ℕ))

/-- 限制到模 q 的同一余类后，还能使用所有不超过 D/q 的模数。 -/
theorem Same.fibre (h : Same D A B) (hq : 0 < q) (j : ℕ) :
    Same (D / q) (DM02.fibre A q j) (DM02.fibre B q j) := by
  intro d hd a _
  obtain ⟨h1, h2⟩ := mem_Icc.mp hd
  have hqd : d * q ∈ Icc 1 D := mem_Icc.mpr
    ⟨Nat.mul_pos h1 hq, (Nat.le_div_iff_mul_le hq).mp h2⟩
  have e := h.sum hqd (fun n => if n % q = j ∧ n % d = a then (1 : ℕ) else 0)
  simp only [Nat.mod_mod_of_dvd _ (dvd_mul_left q d), Nat.mod_mod_of_dvd _ (dvd_mul_right d q)] at e
  simpa only [DM02.fibre, filter_filter, ← sum_filter, sum_const, smul_eq_mul, mul_one] using e

theorem Same.mod_moment (h : Same D A B) (hd : d ∈ Icc 1 D) (k : ℕ) :
    (∑ a ∈ A, a^k) ≡ (∑ b ∈ B, b^k) [MOD d] := by
  have aux (S : Finset ℕ) : (∑ a ∈ S, a^k) ≡ (∑ a ∈ S, (a % d)^k) [MOD d] :=
    Nat.ModEq.sum fun a _ => Nat.ModEq.pow k (show a ≡ a % d [MOD d] from (Nat.mod_mod a d).symm)
  exact (aux A).trans (by rw [h.sum hd (fun n => n^k)]; exact (aux B).symm)

theorem Same.lcm_moment (h : Same D A B) (k : ℕ) :
    (∑ a ∈ A, a^k) ≡ (∑ b ∈ B, b^k) [MOD D.lcmUpto] := by
  rcases le_total (∑ a ∈ A, a^k) (∑ b ∈ B, b^k) with hl | hl
  · exact (Nat.modEq_iff_dvd' hl).mpr (Finset.lcm_dvd fun _ hd =>
      (Nat.modEq_iff_dvd' hl).mp (h.mod_moment hd k))
  · exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' hl).mpr (Finset.lcm_dvd fun _ hd =>
      (Nat.modEq_iff_dvd' hl).mp (h.symm.mod_moment hd k)))

theorem moment_le (ha : A ⊆ Icc 0 N) (k : ℕ) :
    (∑ a ∈ A, a^k) ≤ A.card * N^k := by
  simpa using sum_le_card_nsmul A (fun a => a^k) (N^k)
    (fun a h => Nat.pow_le_pow_left (mem_Icc.mp (ha h)).2 k)

/-- 先用整除，再用与表长和跨度有关的上界，把同余提升为等式。 -/
theorem Same.moment (h : Same D A B) (hd : 1 ≤ D)
    (ha : A ⊆ Icc 0 N) (hb : B ⊆ Icc 0 N) (hk : A.card * N^k < D.lcmUpto) :
    (∑ a ∈ A, a^k) = ∑ b ∈ B, b^k := by
  apply (h.lcm_moment k).eq_of_lt_of_lt ((moment_le ha k).trans_lt hk)
  rw [h.card hd] at hk
  exact (moment_le hb k).trans_lt hk

theorem Same.cubic_moment (h : Same D A B) (hd : 7 ≤ D)
    (ha : A ⊆ Icc 0 (D^3)) (hb : B ⊆ Icc 0 (D^3))
    (hk : (3*k+4)*D.size ≤ D) : (∑ a ∈ A, a^k) = ∑ b ∈ B, b^k := by
  apply h.moment (by omega) ha hb
  have hc : A.card ≤ D^3+1 := by simpa using card_le_card ha
  have hp : D^3+1 ≤ D^4 := by
    have hl : 1 ≤ D^3 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul_left (D^3) hd]
  calc
    _ ≤ D^4 * (D^3)^k := Nat.mul_le_mul_right _ (hc.trans hp)
    _ = D^(3*k+4) := by rw [pow_add, pow_mul, mul_comm]
    _ < (2^D.size)^(3*k+4) := Nat.pow_lt_pow_left (Nat.lt_size_self D) (by omega)
    _ ≤ 2^D := by rw [← pow_mul, mul_comm D.size]; exact Nat.pow_le_pow_right (by decide) hk
    _ ≤ _ := Chebyshev.two_pow_le_lcmUpto hd

/-- 固定一边的一点，另一边的所有距离的乘积吸收全部小模数。 -/
theorem Pair.distance (h : Pair D N A B) {x : ℕ} (hx : x ∈ A) :
    D.lcmUpto ≤ ∏ b ∈ B, Nat.dist x b := by
  obtain ⟨_, _, _, _, hab, hs⟩ := h
  have hp : 0 < ∏ b ∈ B, Nat.dist x b :=
    prod_pos fun b hb => Nat.pos_of_ne_zero fun h0 =>
      disjoint_left.mp hab hx (by
        change x - b + (b - x) = 0 at h0
        exact (show b = x by omega) ▸ hb)
  apply Nat.le_of_dvd hp
  apply Finset.lcm_dvd
  intro m hm
  have hx' : x ∈ fibre A m (x % m) := mem_filter.mpr ⟨hx, rfl⟩
  have hc := card_pos.mpr (show (fibre A m (x % m)).Nonempty from ⟨x,hx'⟩)
  rw [hs m hm _ (mem_range.mpr (Nat.mod_lt _ (mem_Icc.mp hm).1))] at hc
  obtain ⟨b,hb⟩ := card_pos.mp hc
  obtain ⟨hb,hbx⟩ := mem_filter.mp hb
  apply dvd_trans _ (dvd_prod_of_mem (fun z => Nat.dist x z) hb)
  change m ∣ x - b + (b - x)
  exact dvd_add (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hbx.symm))
    (Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hbx))

theorem Pair.lower (h : Pair D N A B) : D.lcmUpto ≤ N^A.card := by
  by_cases hD : 1 ≤ D
  · obtain ⟨x,hx⟩ := h.2.2.1
    apply (h.distance hx).trans
    rw [h.2.2.2.2.2.card hD, ← prod_const]
    refine prod_le_prod fun b hb => ?_
    have hx' := (mem_Icc.mp (h.1 hx)).2
    have hb' := (mem_Icc.mp (h.2.1 hb)).2
    change x - b + (b - x) ≤ N
    omega
  · have : D = 0 := by omega
    subst D
    simp [Nat.lcmUpto]
    have hn : 0 < N := by
      obtain ⟨a,ha⟩ := h.2.2.1
      obtain ⟨b,hb⟩ := h.2.2.2.1
      have hne : a ≠ b := fun he => disjoint_left.mp h.2.2.2.2.1 ha (he.symm ▸ hb)
      have := (mem_Icc.mp (h.1 ha)).2
      have := (mem_Icc.mp (h.2.1 hb)).2
      omega
    exact Nat.one_le_pow _ _ hn

end DM02
