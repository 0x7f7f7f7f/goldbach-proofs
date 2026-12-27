import Mathlib

namespace DgWork

theorem vrank {K I : Type} [Field K] [Fintype I] (n : ℕ) (hn : n ≤ Fintype.card I)
    (a b : I → K) (ha : Function.Injective a) (hb : Function.Injective b)
    (w : Fin n → K) (hw : ∀ i, w i ≠ 0) :
    (Matrix.of fun i j : I => ∑ t : Fin n, a i ^ t.val * w t * b j ^ t.val).rank = n := by
  let M : Matrix I I K := Matrix.of fun i j =>
    ∑ t : Fin n, a i ^ t.val * w t * b j ^ t.val
  change M.rank = n
  apply le_antisymm
  · let A : Matrix I (Fin n) K := Matrix.of fun i t => a i ^ t.val * w t
    let B : Matrix (Fin n) I K := Matrix.of fun t j => b j ^ t.val
    have hM : M = A * B := by
      ext i j
      rw [Matrix.mul_apply]
      rfl
    rw [hM]
    exact (Matrix.rank_mul_le_left A B).trans
      (A.rank_le_card_width.trans (Fintype.card_fin n).le)
  · obtain ⟨e⟩ : Nonempty (Fin n ↪ I) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hn)
    have hM : M.submatrix e e =
        Matrix.vandermonde (a ∘ e) * Matrix.diagonal w *
          (Matrix.vandermonde (b ∘ e)).transpose := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_diagonal,
        Matrix.transpose_apply, Matrix.vandermonde_apply, Function.comp_apply]
    have hu : IsUnit (M.submatrix e e) := by
      rw [Matrix.isUnit_iff_isUnit_det, hM, Matrix.det_mul, Matrix.det_mul,
        Matrix.det_diagonal, Matrix.det_transpose, isUnit_iff_ne_zero]
      exact mul_ne_zero (mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr
        (ha.comp e.injective)) (Finset.prod_ne_zero_iff.mpr (fun i _ => hw i)))
        (Matrix.det_vandermonde_ne_zero_iff.mpr (hb.comp e.injective))
    have h := M.rank_submatrix_le e e
    rwa [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at h

end DgWork

namespace DgWork

open Matrix Finset

theorem complex_rank {l : ℕ} [Fact l.Prime] (hl : Odd l) (N : ℕ) (hN : ¬ l ∣ N)
    (V : Matrix (ZMod l)ˣ (ZMod l)ˣ ℤ)
    (hv : ∀ g h, (V g h : ZMod 2) = if (N : ZMod l) = (↑(h/g) : ZMod l) then 0 else 1) :
    (V.map (fun m => (m:ℂ))).rank = l - 1 := by
  let u := Units.mk0 (N : ZMod l) (mt (ZMod.natCast_eq_zero_iff N l).mp hN)
  let W := V.map (fun m => (m : ZMod 2))
  have hw : W.det ≠ 0 := by
    intro h
    obtain ⟨v, hv0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    let s := ∑ i, v i
    have hconst (i : (ZMod l)ˣ) : v i = s := by
      let g := u⁻¹ * i
      have he (j : (ZMod l)ˣ) : ((N : ZMod l) = (↑(j/g) : ZMod l)) ↔ j = i := by
        change (u.val = (j / g).val) ↔ _
        rw [Units.val_inj, eq_div_iff_mul_eq', show u*g = i by simp [g], eq_comm]
      have hh := congrFun hz g
      change (∑ j, (V g j : ZMod 2) * v j) = 0 at hh
      have hr (j) : (V g j : ZMod 2) * v j = v j - if j = i then v j else 0 := by
        simp only [hv, he]
        split <;> simp
      simp only [hr, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true] at hh
      exact (sub_eq_zero.mp hh).symm
    have hev : Even (l-1) := by
      obtain ⟨r, hr⟩ := hl
      exact ⟨r, by omega⟩
    have hs : s = 0 := by
      calc
        s = ∑ _i : (ZMod l)ˣ, s := Finset.sum_congr rfl fun i _ => hconst i
        _ = 0 := by rw [sum_const, card_univ, ZMod.card_units, nsmul_eq_mul,
          hev.natCast_zmod_two, zero_mul]
    exact hv0 (funext fun i => (hconst i).trans hs)
  have hi : V.det ≠ 0 := by
    intro he
    apply hw
    rw [show W = V.map (fun m => (m : ZMod 2)) from rfl, ← Int.cast_det, he, Int.cast_zero]
  have hc : (V.map (fun m => (m:ℂ))).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hi
  rw [Matrix.rank_of_det_ne_zero hc, ZMod.card_units]

end DgWork

namespace DgWork

theorem split_power {l : ℕ} [Fact l.Prime] (m : ℕ) (hm : m < l)
    (c : ZMod l) (hc : c ≠ 0) :
    ∃ w : Fin (m+1) → ZMod l, (∀ i, w i ≠ 0) ∧
      ∀ a b : ZMod l, (c - a*b)^m = ∑ t : Fin (m+1), a^t.val * w t * b^t.val := by
  refine ⟨fun i => (-1 : ZMod l)^i.val * c^(m-i.val) * (m.choose i.val : ZMod l), ?_, ?_⟩
  · intro i
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ hc)) ?_
    intro h
    have hd := (CharP.cast_eq_zero_iff (ZMod l) l (m.choose i.val)).mp h
    have hf : l ∣ m.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.isLt)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    exact hm.not_ge ((Fact.out : l.Prime).dvd_factorial.mp hf)
  · intro a b
    rw [show c - a*b = (-1 : ZMod l) * (a*b) + c by ring, add_pow,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_pow, mul_pow]
    ring

end DgWork

theorem Conjectures.TriangleLogSaving.Dg01 : (open scoped Classical in
∀ l N : ℕ, ∀ hl : Nat.Prime l, Odd l → 0 < N → Even N → ¬ l ∣ N →
letI : NeZero l := ⟨hl.ne_zero⟩
let U := (ZMod l)ˣ
let val := fun g h : U =>
  let z : ZMod l := (N : ZMod l) - (↑(h / g) : ZMod l)
  if z = 0 then (0:ℤ) else if IsSquare z then 1 else -1
let A : Matrix U U ℂ := fun g h => (val g h : ℂ)
let B : Matrix U U (ZMod l) := fun g h => (val g h : ZMod l)
A.rank = l - 1 ∧ B.rank = (l + 1) / 2) := by
  intro l N hl ho _ _ hd
  let _ : Fact l.Prime := ⟨hl⟩
  intro U val A B
  have h2 := hl.two_le
  constructor
  · refine DgWork.complex_rank ho N hd (Matrix.of val) ?_
    intro g h
    change (val g h : ZMod 2) = _
    dsimp only [val]
    simp only [sub_eq_zero]
    split_ifs <;> norm_num <;> decide
  · have hc : (N : ZMod l) ≠ 0 := fun e => hd ((ZMod.natCast_eq_zero_iff N l).mp e)
    obtain ⟨w,hw,hexp⟩ := DgWork.split_power (l / 2) (by omega) (N : ZMod l) hc
    let a : (ZMod l)ˣ → ZMod l := fun g => g.val⁻¹
    let b : (ZMod l)ˣ → ZMod l := fun h => h.val
    have ha : Function.Injective a := fun _ _ h => Units.ext (inv_injective h)
    have hb : Function.Injective b := fun _ _ h => Units.ext h
    have pow_val (z : ZMod l) :
        (((if z = 0 then (0:ℤ) else if IsSquare z then 1 else -1) : ℤ) : ZMod l) = z^(l/2) := by
      by_cases h : z = 0
      · simp [h,zero_pow (show l/2 ≠ 0 by omega)]
      by_cases hs : IsSquare z
      · simp [h,hs,(ZMod.euler_criterion l h).mp hs]
      · have e := (ZMod.pow_div_two_eq_neg_one_or_one l h).resolve_left
          (mt (ZMod.euler_criterion l h).mpr hs)
        simp [h, hs, e]
    have be : B = Matrix.of fun i j : (ZMod l)ˣ =>
        ∑ t : Fin (l/2+1), a i ^ t.val * w t * b j ^ t.val := by
      ext i j
      change (val i j : ZMod l) = ∑ t : Fin (l/2+1), a i ^ t.val * w t * b j ^ t.val
      rw [← hexp]
      dsimp only [val]
      rw [pow_val, Units.val_div_eq_div_val, div_eq_mul_inv, mul_comm]
    have hsize : l/2+1 ≤ Fintype.card (ZMod l)ˣ := by
      rw [ZMod.card_units]
      obtain ⟨r,hr⟩ := ho
      omega
    obtain ⟨r,hr⟩ := ho
    rw [be, DgWork.vrank _ hsize a b ha hb w hw]
    omega
