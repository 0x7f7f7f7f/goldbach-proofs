import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.OrbitCoeff

-- Uses the divisor estimate and harmonic sum bounds of allezgavin in
-- Sun24ExceptionalSet11Part16.
open Finset S24
open scoped Classical
noncomputable section
namespace HalfSun.OrbitEst

structure Budget (q : ℕ) (D : ℝ) : Prop where
  one : 1 ≤ D
  log : 1 + Real.log q ≤ D
  tau : ∀ n : ℕ, 0 < n → n ≤ q^2 → (n.divisors.card : ℝ) ≤ D

theorem budgets {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → Budget q (C * (q:ℝ)^(ε/5)) := by
  obtain ⟨T,hT,ht⟩ := S24Cone.bxDivisorBound (show 0 < ε/10 by positivity)
  refine ⟨1 + 1/(ε/5) + T, by positivity, fun q hq => ?_⟩
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have ho := Real.one_le_rpow hq' (show 0 ≤ ε/5 by positivity)
  have hl := Real.log_le_rpow_div (Nat.cast_nonneg q) (show 0 < ε/5 by positivity)
  have hn := mul_nonneg hT.le (show 0 ≤ (q:ℝ)^(ε/5) by positivity)
  rw [add_mul, add_mul, one_mul, one_div, inv_mul_eq_div]
  constructor
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg ho (by positivity)) hn
  · exact le_add_of_le_of_nonneg (add_le_add ho hl) hn
  · intro n hp hb
    refine (ht n hp.ne').trans (le_add_of_nonneg_of_le (by positivity) ?_)
    apply mul_le_mul_of_nonneg_left _ hT.le
    calc (n:ℝ) ^ (ε/10) ≤ ((q:ℝ)^2)^(ε/10) := by
            apply Real.rpow_le_rpow (by positivity) _ (by positivity)
            exact_mod_cast hb
         _ = _ := by
            rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q)]
            norm_num
            congr 1
            ring

variable {q : ℕ} [NeZero q]

theorem mul_fiber (i j : ZMod q) :
    (univ.filter (fun c : (ZMod q)ˣ => (c:ZMod q)*i = j)).card ≤ q.gcd i.val := by
  let m := q / q.gcd i.val
  have hq := NeZero.pos q
  have he : q.gcd i.val * m = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left ..))
    (Nat.gcd_pos_of_pos_left i.val hq)
  let f := fun c : (ZMod q)ˣ => (c:ZMod q).val / m
  rw [← card_range (q.gcd i.val)]
  apply card_le_card_of_injOn f
  · intro c _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr (he.symm ▸
      (ZMod.val_lt (c:ZMod q)) : (c:ZMod q).val < q.gcd i.val * m))
  · intro c hc d hd h
    have hh : (c:ZMod q).val * i.val ≡ (d:ZMod q).val * i.val [MOD q] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using
        ((mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm)
    have hr : (c:ZMod q).val % m = (d:ZMod q).val % m := hh.cancel_right_div_gcd hq
    apply Units.ext
    apply ZMod.val_injective q
    change (c:ZMod q).val / m = (d:ZMod q).val / m at h
    exact (Nat.mod_add_div (c:ZMod q).val m).symm.trans
      (by rw [hr,h,Nat.mod_add_div])

def band (q : ℕ) [NeZero q] (b : ZMod q) : Finset ℕ :=
  (Icc 1 (q^2)).filter fun n => (n : ZMod q) = b

private theorem band_sum {D A : ℝ} (H : Budget q D) (hA : (q:ℝ)⁻¹ ≤ A^2) (b : ZMod q) :
    (∑ n ∈ band q b, min (A^2) (n:ℝ)⁻¹) ≤ 2 * D * A^2 := by
  let f := fun n : ℕ => n / q
  have hq := NeZero.pos q
  have hi : Set.InjOn f (band q b) := by
    intro a ha d hd h
    have hr := (ZMod.natCast_eq_natCast_iff' ..).mp
      ((mem_filter.mp ha).2.trans (mem_filter.mp hd).2.symm)
    change a/q = d/q at h
    exact (Nat.mod_add_div a q).symm.trans (by rw [hr,h,Nat.mod_add_div])
  have hs : (band q b).image f ⊆ insert 0 (Icc 1 q) := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have hle : n ≤ q^2 := (mem_Icc.mp (mem_filter.mp hn).1).2
    have hle' : f n ≤ q := by
      apply Nat.le_of_mul_le_mul_right _ hq
      exact (Nat.div_mul_le_self n q).trans (by rw [sq] at hle; exact hle)
    simp only [mem_insert,mem_Icc]
    omega
  let g := fun k : ℕ => if k = 0 then A^2 else (k:ℝ)⁻¹ * A^2
  calc
    _ ≤ ∑ n ∈ band q b, g (f n) := by
      refine sum_le_sum fun n _ => ?_
      dsimp only [g]
      split
      · exact min_le_left ..
      · rename_i h
        have hk : 0 < (f n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
        refine (min_le_right ..).trans ?_
        calc (n:ℝ)⁻¹ ≤ ((f n:ℝ)*q)⁻¹ := by
                rw [← one_div, ← one_div]
                apply one_div_le_one_div_of_le (by positivity)
                exact_mod_cast Nat.div_mul_le_self n q
             _ ≤ _ := by rw [mul_inv]; gcongr
    _ = ∑ k ∈ (band q b).image f, g k := (sum_image hi).symm
    _ ≤ ∑ k ∈ insert 0 (Icc 1 q), g k := by
      apply sum_le_sum_of_subset_of_nonneg hs
      intro k _ _
      unfold g
      split <;> positivity
    _ ≤ 2 * D * A^2 := by
      rw [sum_insert (by simp),show g 0 = A^2 by simp [g]]
      have hh : (∑ k ∈ Icc 1 q, (k:ℝ)⁻¹) ≤ 1 + Real.log q := by
        simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
          using harmonic_le_one_add_log q
      have he : (∑ k ∈ Icc 1 q, g k) = (∑ k ∈ Icc 1 q, (k:ℝ)⁻¹)*A^2 := by
        rw [sum_mul]
        exact sum_congr rfl fun k hk => ite_eq_right (Nat.ne_of_gt (mem_Icc.mp hk).1)
      rw [he, two_mul D,add_mul]
      exact add_le_add (le_mul_of_one_le_left (sq_nonneg A) H.one)
        (mul_le_mul_of_nonneg_right (hh.trans H.log) (sq_nonneg A))

theorem bands {D A : ℝ} (H : Budget q D) (hA : (q:ℝ)⁻¹ ≤ A^2) (b : ZMod q) :
    (∑ n ∈ band q b ∪ band q (-b), min (A^2) (n:ℝ)⁻¹) ≤ 4 * D * A^2 := by
  have hp (n : ℕ) : 0 ≤ min (A^2) (n:ℝ)⁻¹ := le_min (sq_nonneg _) (by positivity)
  let f := fun n : ℕ => min (A^2) (n:ℝ)⁻¹
  calc
    _ ≤ (∑ n ∈ band q b ∪ band q (-b), f n) + ∑ n ∈ band q b ∩ band q (-b), f n :=
      le_add_of_nonneg_right (sum_nonneg fun n _ => hp n)
    _ = (∑ n ∈ band q b, f n) + ∑ n ∈ band q (-b), f n := sum_union_inter
    _ ≤ 2 * D * A^2 + 2 * D * A^2 := add_le_add (band_sum H hA b) (band_sum H hA (-b))
    _ = _ := by ring

end HalfSun.OrbitEst
