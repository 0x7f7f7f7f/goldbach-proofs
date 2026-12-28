import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalSectorProduct
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalMirrorDuality
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalExchangeBounds
-- SPDX-License-Identifier: Apache-2.0

section
/-! Bounded expansion of a relation in the even trace basis. -/

namespace HeckeResearch.Frozen
open Finset Filter HeckeShadow HeckeShadow.Balance HeckeShadow.Ray HeckeResearch.DeltaAngles Ogp01AnglesFixedProof.GLPrime.Line.Satake
open scoped Classical Topology ComplexConjugate
noncomputable section

def A (m p : ℕ) := Uval (2*m) p

theorem A_zero (p : ℕ) : A 0 p = 1 := rfl

theorem A_one (p : ℕ) : A 1 p = (2*HeckeShadow.val p)^2 - 1 := by
  simp only [A,Uval,P,sq]

def meets (i j r : ℕ) : Prop := i ≤ j+r ∧ j ≤ i+r ∧ r ≤ i+j

theorem meets_comm (i j r : ℕ) : meets i j r ↔ meets j i r := by
  unfold meets;omega

theorem A_product_le {i j : ℕ} (h : i ≤ j) (p : ℕ) :
    A i p * A j p = ∑ k ∈ Icc (j-i) (i+j), A k p := by
  unfold A Uval
  rw [P_product _ (by omega)]
  refine sum_bij' (fun k _ => k+(j-i)) (fun k _ => k-(j-i)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    exact mem_Icc.mpr (by omega)
  · intro k hk
    rw [mem_Icc] at hk
    exact mem_range.mpr (by omega)
  · intro k _
    omega
  · intro k hk
    rw [mem_Icc] at hk
    omega
  intro k _
  congr 1
  omega

theorem A_product {i j D : ℕ} (hd : i+j ≤ D) (p : ℕ) :
    A i p * A j p =
      ∑ k ∈ range (D+1), (if meets i j k then (1:ℝ) else 0) * A k p := by
  have aux (u v : ℕ) (hu : u ≤ v) (hv : u+v ≤ D) :
      A u p * A v p =
        ∑ k ∈ range (D+1), (if meets u v k then (1:ℝ) else 0) * A k p := by
    have e : ((range (D+1)).filter fun k => meets u v k) = Icc (v-u) (u+v) := by
      ext k
      rw [mem_filter,mem_range,mem_Icc,meets]
      omega
    rw [A_product_le hu,← e,sum_filter]
    simp only [ite_mul,one_mul,zero_mul]
  rcases le_total i j with h|h
  · exact aux i j h hd
  rw [mul_comm,aux j i h (by omega)]
  exact sum_congr rfl fun k _ => by simp only [meets_comm j i]

def shiftEntry (z : ℝ) (j k : ℕ) : ℝ :=
  (if meets 1 j k then 1 else 0) + (if j=k then 1-(2*z)^2 else 0)

def linearA (d : ℕ) (c : ℕ → ℝ) (p : ℕ) := ∑ k ∈ range (d+1), c k * A k p

def mult (d : ℕ) (c : ℕ → ℝ) (z : ℝ) (k : ℕ) :=
  ∑ j ∈ range (d+1), c j * shiftEntry z j k

def factor (z : ℝ) (p : ℕ) := (2*HeckeShadow.val p)^2 - (2*z)^2

theorem shift_expand (z : ℝ) {d j : ℕ} (hj : j ≤ d) (p : ℕ) :
    factor z p * A j p = linearA (d+1) (shiftEntry z j) p := by
  have hh : factor z p = A 1 p + (1-(2*z)^2) := by rw [factor,A_one];ring
  rw [hh,add_mul,A_product (show 1+j ≤ d+1 by omega),linearA]
  simp only [shiftEntry,add_mul,sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · simp
  intro k _ hk
  rw [ite_eq_right (Ne.symm hk),zero_mul]

theorem mult_expand (z : ℝ) (d : ℕ) (c : ℕ → ℝ) (p : ℕ) :
    factor z p * linearA d c p = linearA (d+1) (mult d c z) p := by
  rw [linearA,mul_sum]
  unfold linearA mult
  simp only [sum_mul]
  rw [sum_comm (s := range (d+1+1))]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_left_comm,shift_expand z (Nat.le_of_lt_succ (mem_range.mp hj)),linearA,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mult_leading (z : ℝ) (d : ℕ) (c : ℕ → ℝ) :
    mult d c z (d+1) = c d := by
  rw [mult,sum_eq_single_of_mem d (mem_range.mpr (by omega))]
  · have h : meets 1 d (d+1) := by unfold meets;omega
    simp [shiftEntry,h]
  intro j hj he
  have hj' := mem_range.mp hj
  have h : ¬meets 1 j (d+1) := by unfold meets;omega
  simp [shiftEntry,h,show j ≠ d+1 by omega]

def relation (T : Finset ℝ) (p : ℕ) := ∏ z ∈ T, factor z p

theorem expand (T : Finset ℝ) :
    ∃ c : ℕ → ℝ, c T.card = 1 ∧ ∀ p, relation T p = linearA T.card c p := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,rfl,fun p => by simp [relation,linearA,A_zero]⟩
  | @insert z T hz ih =>
    obtain ⟨c,hc,h⟩ := ih
    rw [card_insert_of_notMem hz]
    refine ⟨mult T.card c z,(mult_leading z _ _).trans hc,fun p => ?_⟩
    rw [← mult_expand,← h,relation,prod_insert hz]
    rfl

end
end HeckeResearch.Frozen
end

section
/-! A single bounded linear combination with no trivial character. -/

namespace HeckeResearch.Frozen
open Finset Filter HeckeShadow HeckeShadow.Balance HeckeShadow.Ray HeckeResearch.DeltaAngles Ogp01AnglesFixedProof.GLPrime.Line.Satake
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {s d i : ℕ} {c : ℕ → ℝ}

def corr (s i : ℕ) (c : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ range (s+1), (c j/c i) * if meets i j k then (1:ℝ) else 0

theorem corr_zero (hi : i ≤ s) (hh : c i ≠ 0) : corr s i c 0 = 1 := by
  rw [corr,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · have hm : meets i i 0 := by unfold meets;omega
    rw [ite_eq_left hm,div_self hh,mul_one]
  intro j _ hj
  rw [ite_eq_right (by unfold meets;omega),mul_zero]

theorem corr_bound (hc : ∀ j ≤ s, |c j| ≤ |c i|) (k : ℕ) :
    |corr s i c k| ≤ (s:ℝ)+1 := by
  by_cases hi : c i = 0
  · simp [corr,hi]; positivity
  calc
    _ ≤ ∑ j ∈ range (s+1), |(c j/c i) * if meets i j k then (1:ℝ) else 0| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range (s+1), (1:ℝ) := by
      refine sum_le_sum fun j hj => ?_
      split_ifs
      · rw [mul_one,abs_div,div_le_one (abs_pos.mpr hi)]
        exact hc j (by have := mem_range.mp hj;omega)
      norm_num
    _ = _ := by simp

theorem corr_eq (hi : i ≤ s) (hd : s ≤ d) (p : ℕ) :
    (A i p * linearA s c p) / c i = linearA (2*d) (corr s i c) p := by
  unfold linearA corr
  rw [mul_sum,sum_div]
  simp only [sum_mul]
  rw [sum_comm (s := range (2*d+1))]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [mul_left_comm,A_product (show i+j ≤ 2*d by omega),mul_sum,sum_div]
  exact sum_congr rfl fun _ _ => by ring

def signal (m : ℕ) (v : ℕ → ℝ) (p : ℕ) :=
  ∑ j ∈ Icc 1 m, v j * A j p

theorem corr_signal (hi : i ≤ s) (hd : s ≤ d) (hh : c i ≠ 0) (p : ℕ) :
    1 - signal (2*d) (fun k => -corr s i c k) p = (A i p * linearA s c p) / c i := by
  rw [corr_eq hi hd,linearA]
  have he : range (2*d+1) = insert 0 (Icc 1 (2*d)) := by
    ext k
    rw [mem_range,mem_insert,mem_Icc]
    omega
  rw [he,sum_insert (by simp),corr_zero hi hh,A_zero]
  simp [signal,sub_eq_add_neg]

theorem small_signal {T : Finset ℝ} (ht : T.card ≤ d) :
    ∃ v : ℕ → ℝ, (∀ j, |v j| ≤ (d:ℝ)+1) ∧ ∀ p : ℕ, p.Prime →
      |1-signal (2*d) v p| ≤ (2*d+1:ℝ) * |relation T p| := by
  obtain ⟨c,hc,he⟩ := expand T
  obtain ⟨i,hi,hh⟩ := exists_max_image (range (T.card+1)) (fun j => |c j|)
    ⟨T.card,mem_range.mpr (by omega)⟩
  have hci : 1 ≤ |c i| := by
    simpa [hc] using hh T.card (mem_range.mpr (by omega))
  have hi' : i ≤ T.card := Nat.le_of_lt_succ (mem_range.mp hi)
  have hci' := abs_pos.mp (zero_lt_one.trans_le hci)
  refine ⟨fun j => -corr T.card i c j,fun j => ?_,fun p hp => ?_⟩
  · rw [abs_neg]
    exact (corr_bound (fun k hk => hh k (mem_range.mpr (by omega))) j).trans (by gcongr)
  rw [corr_signal hi' ht hci',he,abs_div,abs_mul]
  refine (div_le_self (by positivity) hci).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hh' := Uval_le hp (2*i)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh'
  exact hh'.trans (by gcongr; omega)

end
end HeckeResearch.Frozen
end

section
/-! A failed reflection-free representation forces an almost exact linear relation. -/

namespace HeckeResearch.Frozen
open Finset Filter HeckeShadow HeckeShadow.Balance HeckeShadow.Ray HeckeResearch.DeltaAngles Ogp01AnglesFixedProof.GLPrime.Line.Satake
open scoped Classical Topology ComplexConjugate
noncomputable section

variable {n d p : ℕ} {z : ℝ} {T : Finset ℝ}

lemma factor_bd (hx : |HeckeShadow.val p| ≤ 1) (hz : |z| ≤ 1) :
    |factor z p| ≤ 8 * |HeckeShadow.val p-z| := by
  have e : factor z p = 4*(HeckeShadow.val p+z)*(HeckeShadow.val p-z) := by
    unfold factor;ring
  rw [e,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  gcongr
  linarith only [abs_add_le (HeckeShadow.val p) z,hx,hz]

lemma relation_bd (hx : |HeckeShadow.val p| ≤ 1) (hz : ∀ z ∈ T, |z| ≤ 1) (ht : T.card ≤ d) :
    |relation T p| ≤ 8^d * ∏ z ∈ T, |HeckeShadow.val p-z| := by
  rw [relation,abs_prod]
  calc
    _ ≤ ∏ z ∈ T, 8 * |HeckeShadow.val p-z| :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun z h => factor_bd hx (hz z h))
    _ ≤ _ := by
      rw [prod_mul_distrib,prod_const]
      gcongr
      norm_num

lemma amplitude_bd (hn : 4032 ≤ n) (hp : p ∈ primes n) (hz : ∀ z ∈ T, |z| ≤ 1)
    (ht : T.card ≤ d) : amplitude T p ≤ Real.log n * 2^d := by
  have hl := Real.log_natCast_nonneg n
  apply mul_le_mul (wt_bound (by omega) hp).2 _ (by positivity) hl
  calc
    _ ≤ ∏ _z ∈ T, (2:ℝ) := prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun z h => by linarith only [abs_sub (HeckeShadow.val p) z,val_bound hn hp,hz z h])
    _ ≤ _ := by rw [prod_const];gcongr;norm_num

def defect (n m : ℕ) (a : Fin 30) (v : ℕ → ℝ) :=
  ∑ p ∈ part (primes n) a, wt p * |1 - signal m v p|

def allowance (d : ℕ) (X : ℝ) : ℝ := (2*d+1:ℝ) * sensitivity d * 16^d * Real.log X

lemma one_peak {K i : ℕ} (hn : 4032 ≤ n) (h : peak n K i) (hK : K ≤ sensitivity (order n)) :
    ∃ v : ℕ → ℝ, (tag i).val.Coprime 30 ∧ (∀ j, |v j| ≤ (order n:ℝ)+1) ∧
      defect n (2*order n) (tag i) v ≤ allowance (order n) n := by
  obtain ⟨T,hT,ht,hw⟩ := h.2
  have hi : i ∈ part (primes n) (tag i) := mem_filter.mpr ⟨h.1,rfl⟩
  have hs : part (primes n) (tag i) ⊆ primes n := filter_subset _ _
  have hz (z : ℝ) (h : z ∈ T) : |z| ≤ 1 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hT h)
    exact val_bound hn (hs hj)
  obtain ⟨v,hv,he⟩ := small_signal ht
  refine ⟨v,reduced (by omega) ⟨i,hi⟩,hv,?_⟩
  let d := order n
  have hl := Real.log_natCast_nonneg n
  calc
    _ ≤ (2*d+1:ℝ)*8^d * ∑ p ∈ part (primes n) (tag i), amplitude T p := by
      rw [defect,mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hx := relation_bd (val_bound hn (hs hp)) hz ht
      have hp0 := le_trans zero_le_one (wt_bound (by omega) (hs hp)).1
      refine (mul_le_mul_of_nonneg_left ((he p (prime_facts (hs hp)).1).trans
        (mul_le_mul_of_nonneg_left hx (by positivity))) hp0).trans_eq ?_
      unfold amplitude d
      ring
    _ ≤ (2*d+1:ℝ)*8^d * (K * (Real.log n * 2^d)) :=
      mul_le_mul_of_nonneg_left (hw.le.trans (mul_le_mul_of_nonneg_left
        (amplitude_bd hn h.1 hz ht) (by positivity))) (by positivity)
    _ ≤ (2*d+1:ℝ)*8^d * (sensitivity d * (Real.log n * 2^d)) := by gcongr
    _ = _ := by
      rw [allowance,show (16:ℝ) = 8*2 by norm_num,mul_pow]
      unfold d
      ring

theorem forces (hn : 4032 ≤ n) (h : ¬goal n) :
    ∃ (a : Fin 30) (v : ℕ → ℝ), a.val.Coprime 30 ∧ (∀ j, |v j| ≤ (order n:ℝ)+1) ∧
      defect n (2*order n) a v ≤ allowance (order n) n := by
  rcases Ray.must_peak h with ⟨i,hi,_⟩ | ⟨i,hi,_⟩
  · exact ⟨_,one_peak hn hi (by unfold sensitivity;omega)⟩
  exact ⟨_,one_peak hn hi le_rfl⟩

end
end HeckeResearch.Frozen
end

section
/-! The total error of the relation is subpolynomial on the full scale. -/

namespace HeckeResearch.Frozen
open Finset Filter HeckeShadow HeckeShadow.Balance HeckeShadow.Ray HeckeResearch.DeltaAngles Ogp01AnglesFixedProof.GLPrime.Line.Satake
open scoped Classical Topology ComplexConjugate
noncomputable section

lemma exponential_budget {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (16:ℝ)^order n ≤ (n:ℝ)^ε := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hpow := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 7/8)).comp hlog
  filter_upwards [hpow.eventually_ge_atTop (45 / ε),hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with n hg hl hn
  change 1 ≤ Real.log n at hl
  change 45/ε ≤ Real.log n ^ (7/8:ℝ) at hg
  rw [div_le_iff₀ hε] at hg
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < Real.log n := by linarith
  rw [← Real.rpow_natCast]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 16),Real.rpow_def_of_pos hp,Real.exp_le_exp]
  calc
    _ ≤ 15 * (3 * Real.log n ^ (1/8:ℝ)) := by
      apply mul_le_mul _ _ (by positivity) (by norm_num)
      · linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)]
      linarith only [order_bound hl]
    _ = 45 * Real.log n ^ (1/8:ℝ) := by ring
    _ ≤ (Real.log n ^ (7/8:ℝ) * ε) * Real.log n ^ (1/8:ℝ) := by gcongr
    _ = _ := by
      rw [mul_right_comm,← Real.rpow_add ht,show (7/8:ℝ)+1/8=1 by norm_num,Real.rpow_one]

theorem small_allowance {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, allowance (order n) n ≤ (n:ℝ)^ε := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [log_growth 3 (ε/2) 34560 (by positivity) (by norm_num),
    exponential_budget (half_pos hε),hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with n hg hb hl hn
  change 1 ≤ Real.log n at hl
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 0 < Real.log n := by linarith
  have hx : 2*(order n:ℝ)+1 ≤ 6 * Real.log n := by linarith only [order_le hl]
  have hy : (sensitivity (order n):ℝ) ≤ 5760 * Real.log n := by
    rw [sensitivity];push_cast;linarith only [order_le hl]
  calc
    _ ≤ (6 * Real.log n) * (5760 * Real.log n) * (n:ℝ)^(ε/2) * Real.log n := by
      unfold allowance;gcongr
    _ = (34560 * Real.log n ^ (3:ℝ)) * (n:ℝ)^(ε/2) := by
      rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast];ring
    _ ≤ (n:ℝ)^(ε/2) * (n:ℝ)^(ε/2) := by gcongr
    _ = _ := by rw [← Real.rpow_add hp,add_halves]

theorem necessary {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ¬goal n →
    ∃ (a : Fin 30) (v : ℕ → ℝ), a.val.Coprime 30 ∧ (∀ j, |v j| ≤ (order n:ℝ)+1) ∧
      defect n (2*order n) a v ≤ (n:ℝ)^ε := by
  filter_upwards [small_allowance hε,eventually_ge_atTop (4032:ℕ)] with n he hn h
  obtain ⟨a,v,ha,hv,hd⟩ := forces hn h
  exact ⟨a,v,ha,hv,hd.trans he⟩

end
end HeckeResearch.Frozen
end
