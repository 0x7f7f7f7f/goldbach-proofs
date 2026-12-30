import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Base

open Finset
open scoped ComplexConjugate
namespace Heads

private lemma ph_char {q : ℕ} [NeZero q] (s n : ℕ) :
    ph q s n = ZMod.stdAddChar ((s : ZMod q) * (n : ZMod q)) := by
  have h := ZMod.stdAddChar_coe (N := q) ((s*n : ℕ) : ℤ)
  unfold ph
  push_cast at h ⊢
  rw [h]
  congr 1
  ring

theorem full_orth (q m n : ℕ) (hq : 0 < q) :
    ∑ s ∈ Icc 1 q, conj (ph q s m) * ph q s n =
      if n ≡ m [MOD q] then (q : ℂ) else 0 := by
  let : NeZero q := ⟨hq.ne'⟩
  calc
    _ = ∑ x : ZMod q, ZMod.stdAddChar (x * ((n : ZMod q) - (m : ZMod q))) := by
      refine sum_bij (fun s _ => (((s-1 : ℕ) : ZMod q) + 1)) (by simp) ?_ ?_ ?_
      · intro a ha b hb he
        rw [mem_Icc] at ha hb
        have e := congrArg ZMod.val (add_right_cancel he)
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at e
        omega
      · intro x _
        refine ⟨(x-1).val + 1, mem_Icc.mpr ⟨by omega, (x-1).val_lt⟩, ?_⟩
        simp
      · intro s hs
        have hs' := (mem_Icc.mp hs).1
        rw [← Nat.cast_one (R := ZMod q), ← Nat.cast_add, Nat.sub_add_cancel hs',
          ph_char, ph_char, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
        congr 1
        ring
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card]
      simp only [sub_eq_zero, ZMod.natCast_eq_natCast_iff]
      split <;> simp_all

private lemma full_energy (P : ℕ → ℕ) (T q : ℕ) (hq : 0 < q) :
    ∑ s ∈ Icc 1 q, ‖waves P T q s‖ ^ 2 =
      ∑ j ∈ range T, (((range T).filter fun k => P j ≡ P k [MOD q]).card : ℝ) * q := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    waves, map_sum, starRingEnd_self_apply, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  simp_rw [full_orth q _ _ hq, ← sum_filter]
  simp


private def lead : ℕ := 36 * 96 ^ 4

private lemma van_dvd {a r q z : ℕ} (x : Fin 5 → ℕ) (hx : StrictMono x)
    (he : ∀ i, z ≡ poly a r (x i) [MOD q]) :
    q ∣ (∏ i, ∏ j ∈ Ioi i, (x j - x i)) * lead := by
  let b : ZMod q := (r : ZMod q) + 96
  let c := b * ((a : ZMod q) + 6 * b)
  let d := 96 * ((a : ZMod q) + 12 * b)
  let e : ZMod q := 6 * 96 ^ 2
  let w : Fin 5 → ZMod q :=
    ![(a : ZMod q)^4 + c^2 - (z : ZMod q), 2*c*d, d^2+2*c*e, 2*d*e, (lead : ZMod q)]
  let v : Fin 5 → ZMod q := fun i => x i
  let M := Matrix.vandermonde v
  have hv : M.mulVec w = 0 := by
    funext i
    change (∑ j : Fin 5, M i j * w j) = 0
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (he i)
    dsimp only [w]
    rw [h]
    simp [M, Matrix.vandermonde_apply, Fin.sum_univ_succ, v, lead,
      c, d, e, b, poly, yy, step]
    ring
  have hd := congrArg (fun y => M.adjugate.mulVec y) hv
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec] at hd
  have hh : M.det * (lead : ZMod q) = 0 := congrFun hd (4 : Fin 5)
  rw [show M = Matrix.vandermonde v from rfl, Matrix.det_vandermonde] at hh
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_mul, Nat.cast_prod]
  refine Eq.trans ?_ hh
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [Nat.cast_prod]
  exact prod_congr rfl fun j hj => Nat.cast_sub (hx (mem_Ioi.mp hj)).le

private lemma ten (b : ℕ) : (∏ i : Fin 5, ∏ _j ∈ Ioi i, b) = b ^ 10 := by
  simp_rw [prod_const]
  rw [prod_pow_eq_pow_sum, show (∑ i : Fin 5, (Ioi i).card) = 10 by decide]

private lemma few {a r q z U t : ℕ} (hu : 1 ≤ U) (h : U^10 < q)
    (S : Finset ℕ) (he : ∀ x ∈ S, z ≡ poly a r x [MOD q])
    (ht : ∀ x ∈ S, x * lead / U = t) : S.card ≤ 4 := by
  by_contra! hc
  obtain ⟨s, hs, h5⟩ := exists_subset_card_eq (show 5 ≤ S.card by omega)
  let x := s.orderEmbOfFin h5
  have hx : StrictMono x := x.strictMono
  have hm (i) : x i ∈ S := hs (s.orderEmbOfFin_mem h5 i)
  have hb (i j) : (x j - x i) * lead ≤ U := by
    have hj := Nat.lt_mul_of_div_lt ((ht _ (hm j)).trans_lt (Nat.lt_succ_self t)) hu
    have hi := Nat.div_mul_le_self (x i * lead) U
    rw [ht _ (hm i)] at hi
    rw [Nat.succ_mul] at hj
    rw [Nat.sub_mul]
    omega
  have hl : 0 < lead := by decide
  have hp : 0 < ∏ i, ∏ j ∈ Ioi i, (x j - x i) :=
    prod_pos fun i _ => prod_pos fun j hj => Nat.sub_pos_of_lt (hx (mem_Ioi.mp hj))
  apply (not_le.mpr h)
  calc
    q ≤ (∏ i, ∏ j ∈ Ioi i, (x j - x i)) * lead :=
      Nat.le_of_dvd (Nat.mul_pos hp hl) (van_dvd x hx fun i => he _ (hm i))
    _ ≤ (∏ i, ∏ j ∈ Ioi i, (x j - x i)) * lead^10 :=
      Nat.mul_le_mul_left _ (Nat.le_pow (by decide))
    _ = ∏ i, ∏ j ∈ Ioi i, (x j - x i) * lead := by simp_rw [prod_mul_distrib, ten]
    _ ≤ ∏ i : Fin 5, ∏ _j ∈ Ioi i, U :=
      prod_le_prod fun i _ => prod_le_prod fun j _ => hb i j
    _ = _ := ten U


private lemma fiber (a r U T q z : ℕ) (hu : 1 ≤ U) (h : U^10 < q) :
    ((range T).filter fun k => z ≡ poly a r k [MOD q]).card ≤ (T * lead / U + 1) * 4 := by
  let S := (range T).filter fun k => z ≡ poly a r k [MOD q]
  let f := fun x : ℕ => x * lead / U
  let D := T * lead / U + 1
  have hm : Set.MapsTo f (S : Set ℕ) (range D : Set ℕ) := by
    intro x hx
    have hx' := mem_range.mp (mem_filter.mp (show x ∈ S from hx)).1
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.mul_le_mul_right lead hx'.le)))
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _t ∈ range D, 4 := by
      refine sum_le_sum fun t _ => few (a := a) (r := r) (z := z) (t := t) hu h _ ?_ ?_
      · intro x hx
        exact (mem_filter.mp (mem_filter.mp hx).1).2
      · exact fun x hx => (mem_filter.mp hx).2
    _ = _ := by simp [D]

theorem energy (a r U T q : ℕ) (hu : 1 ≤ U) (h : U^10 < q) :
    ∑ s ∈ fr q, ‖waves (poly a r) T q s‖^2 ≤
      1000000000000 * (q : ℝ) * ((T:ℝ)^2 / U + T) := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) h
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (show fr q ⊆ Icc 1 q from filter_subset _ _) (fun _ _ _ => sq_nonneg _)) ?_
  rw [full_energy _ _ _ hq]
  calc
    _ ≤ ∑ _j ∈ range T, (((T : ℝ) * lead / U + 1) * 4) * q := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hf := Nat.cast_le (α := ℝ) |>.mpr (fiber a r U T q (poly a r j) hu h)
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hf
      refine hf.trans (mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) (by positivity))
      simpa only [Nat.cast_mul] using (Nat.cast_div_le (α := ℝ) (m := T*lead) (n := U))
    _ = (4*(lead : ℝ)) * (q : ℝ) * ((T:ℝ)^2 / U) + 4 * q * T := by
      rw [sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ 1000000000000 * (q : ℝ) * ((T:ℝ)^2 / U) + 1000000000000 * q * T := by
      gcongr <;> norm_num [lead]
    _ = _ := by ring

end Heads
