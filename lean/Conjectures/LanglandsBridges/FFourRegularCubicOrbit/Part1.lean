import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Algebra.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

open scoped BigOperators

namespace F4CubicOrbit

def f4_len (i : Fin 4) : ℤ := if i.val < 2 then 2 else 1

def f4_B (x y : Fin 4 → ℤ) : ℤ :=
  (∑ i : Fin 4, f4_len i * x i * y i) - 2 * x 0 * y 1 - 2 * x 1 * y 2 - x 2 * y 3

def f4_Bf (x y : Fin 4 → ℤ) : ℤ :=
  2 * x 0 * y 0 + 2 * x 1 * y 1 + x 2 * y 2 + x 3 * y 3 -
    2 * x 0 * y 1 - 2 * x 1 * y 2 - x 2 * y 3

theorem f4_B_eq_Bf_ring (x y : Fin 4 → ℤ) : f4_B x y = f4_Bf x y := by
  dsimp only [f4_B, f4_Bf, f4_len]
  rw [Fin.sum_univ_four]
  have h0 : ((0 : Fin 4).val < 2) = True := eq_true (by decide)
  have h1 : ((1 : Fin 4).val < 2) = True := eq_true (by decide)
  have h2 : ((2 : Fin 4).val < 2) = False := eq_false (by decide)
  have h3 : ((3 : Fin 4).val < 2) = False := eq_false (by decide)
  simp only [h0, h1, h2, h3, ↓reduceIte]
  ring

def f4_e (i j : Fin 4) : ℤ := if i = j then 1 else 0

def f4_v4 (a b c d : ℤ) (q : Fin 4) : ℤ :=
  if q.val < 2 then (if q.val = 0 then a else b) else (if q.val = 2 then c else d)

def f4_ht (x : Fin 4 → ℤ) : ℤ := x 0 + x 1 + x 2 + x 3

theorem f4_ht_eq_sum (x : Fin 4 → ℤ) : (∑ i : Fin 4, x i) = f4_ht x := by
  rw [Fin.sum_univ_four]; rfl

def f4_pos (i : Fin 24) : Fin 4 → ℤ :=
  (ite (i.val<12)
  (ite (i.val<6) (ite (i.val<3) (ite (i.val<1) (f4_v4 0 0 0 1) (ite (i.val<2) (f4_v4 0 0 1 0) (f4_v4 0 1 0 0))) (ite (i.val<4) (f4_v4 1 0 0 0) (ite (i.val<5) (f4_v4 0 0 1 1) (f4_v4 0 1 1 0)))) (ite (i.val<9) (ite (i.val<7) (f4_v4 1 1 0 0) (ite (i.val<8) (f4_v4 0 1 1 1) (f4_v4 0 1 2 0))) (ite (i.val<10) (f4_v4 1 1 1 0) (ite (i.val<11) (f4_v4 0 1 2 1) (f4_v4 1 1 1 1)))))
  (ite (i.val<18) (ite (i.val<15) (ite (i.val<13) (f4_v4 1 1 2 0) (ite (i.val<14) (f4_v4 0 1 2 2) (f4_v4 1 1 2 1))) (ite (i.val<16) (f4_v4 1 2 2 0) (ite (i.val<17) (f4_v4 1 1 2 2) (f4_v4 1 2 2 1)))) (ite (i.val<21) (ite (i.val<19) (f4_v4 1 2 2 2) (ite (i.val<20) (f4_v4 1 2 3 1) (f4_v4 1 2 3 2))) (ite (i.val<22) (f4_v4 1 2 4 2) (ite (i.val<23) (f4_v4 1 3 4 2) (f4_v4 2 3 4 2))))))

def f4_pack4 (v : Fin 4 → ℤ) : ℤ :=
  ((v 0 * 16 + v 1) * 16 + v 2) * 16 + v 3

def f4_find_pos_packed (k : ℤ) : Fin 24 :=
  (ite (k<4369)
  (ite (k<288) (ite (k<256) (ite (k<16) 0 (ite (k<17) 1 4)) (ite (k<272) 2 (ite (k<273) 5 7))) (ite (k<4096) (ite (k<289) 8 (ite (k<290) 10 13)) (ite (k<4352) 3 (ite (k<4368) 6 9))))
  (ite (k<4642) (ite (k<4386) (ite (k<4384) 11 (ite (k<4385) 12 14)) (ite (k<4640) 16 (ite (k<4641) 15 17))) (ite (k<4674) (ite (k<4657) 18 (ite (k<4658) 19 20)) (ite (k<4930) 21 (ite (k<9026) 22 23)))))

def f4_find_pos (v : Fin 4 → ℤ) : Fin 24 := f4_find_pos_packed (f4_pack4 v)

theorem f4_sos (v : Fin 4 → ℤ) :
    12 * f4_Bf v v =
      6 * (2 * v 0 - v 1) ^ 2 + 2 * (3 * v 1 - 2 * v 2) ^ 2 +
      (2 * v 2 - 3 * v 3) ^ 2 + 3 * (v 3) ^ 2 := by
  dsimp only [f4_Bf]; ring

def f4_box_check : Bool :=
  (List.finRange 3).all (fun x0 =>
    (List.finRange 4).all (fun x1 =>
      (List.finRange 5).all (fun x2 =>
        (List.finRange 3).all (fun x3 =>
          let v : Fin 4 → ℤ := f4_v4 (x0.val : ℤ) (x1.val : ℤ) (x2.val : ℤ) (x3.val : ℤ)
          let b := f4_Bf v v
          if b = 1 ∨ b = 2 then decide (v 0 = f4_pos (f4_find_pos v) 0 ∧ v 1 = f4_pos (f4_find_pos v) 1 ∧ v 2 = f4_pos (f4_find_pos v) 2 ∧ v 3 = f4_pos (f4_find_pos v) 3) else true))))

theorem f4_box_check_true : f4_box_check = true := by decide

theorem f4_pos_iff (v : Fin 4 → ℤ) :
    ((∀ i : Fin 4, 0 ≤ v i) ∧ (f4_B v v = 1 ∨ f4_B v v = 2)) ↔
      ∃ idx : Fin 24, v = f4_pos idx := by
  rw [f4_B_eq_Bf_ring]
  constructor
  · rintro ⟨hnn, hb⟩
    have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
    have hsos := f4_sos v
    have hb24 : 12 * f4_Bf v v ≤ 24 := by rcases hb with h | h <;> linarith
    have hv3 : v 3 < 3 := by nlinarith [sq_nonneg (2 * v 0 - v 1), sq_nonneg (3 * v 1 - 2 * v 2), sq_nonneg (2 * v 2 - 3 * v 3)]
    have hv2 : v 2 < 5 := by nlinarith [sq_nonneg (2 * v 0 - v 1), sq_nonneg (3 * v 1 - 2 * v 2)]
    have hv1 : v 1 < 4 := by nlinarith [sq_nonneg (2 * v 0 - v 1), sq_nonneg (2 * v 2 - 3 * v 3), sq_nonneg (v 3)]
    have hv0 : v 0 < 3 := by nlinarith [sq_nonneg (3 * v 1 - 2 * v 2), sq_nonneg (2 * v 2 - 3 * v 3), sq_nonneg (v 3)]
    let i0 : Fin 3 := ⟨(v 0).toNat, by omega⟩
    let i1 : Fin 4 := ⟨(v 1).toNat, by omega⟩
    let i2 : Fin 5 := ⟨(v 2).toNat, by omega⟩
    let i3 : Fin 3 := ⟨(v 3).toNat, by omega⟩
    have hv_eq : v = f4_v4 (i0.val : ℤ) (i1.val : ℤ) (i2.val : ℤ) (i3.val : ℤ) := by
      ext j; fin_cases j <;> dsimp [f4_v4, i0, i1, i2, i3] <;> omega
    have hchk := f4_box_check_true
    dsimp only [f4_box_check] at hchk
    rw [List.all_eq_true] at hchk
    have h_0 := hchk i0 (List.mem_finRange i0); rw [List.all_eq_true] at h_0
    have h_1 := h_0 i1 (List.mem_finRange i1); rw [List.all_eq_true] at h_1
    have h_2 := h_1 i2 (List.mem_finRange i2); rw [List.all_eq_true] at h_2
    have h_3 := h_2 i3 (List.mem_finRange i3)
    rw [← hv_eq] at h_3
    simp only [hb, ↓reduceIte, decide_eq_true_eq] at h_3
    refine ⟨f4_find_pos v, ?_⟩
    ext j; fin_cases j
    · exact h_3.1
    · exact h_3.2.1
    · exact h_3.2.2.1
    · exact h_3.2.2.2
  · rintro ⟨idx, rfl⟩
    revert idx; decide

theorem f4_find_pos_eq : ∀ x : Fin 24, f4_find_pos (f4_pos x) = x := by decide

theorem f4_pos_injective : Function.Injective f4_pos := by
  intro i j h
  rw [← f4_find_pos_eq i, ← f4_find_pos_eq j, h]

private noncomputable def f4_perm_of_a (a : Fin 24 → Fin 4 → ℤ)
    (ha_inj : Function.Injective a)
    (ha_rng : ∀ v, v ∈ Set.range a ↔ (∀ i, 0 ≤ v i) ∧ (f4_B v v = 1 ∨ f4_B v v = 2)) :
    Equiv.Perm (Fin 24) := by
  have hg : ∀ i : Fin 24, ∃ idx : Fin 24, a i = f4_pos idx := fun i =>
    (f4_pos_iff (a i)).mp ((ha_rng (a i)).mp ⟨i, rfl⟩)
  let g : Fin 24 → Fin 24 := fun i => Classical.choose (hg i)
  have hg_spec : ∀ i, a i = f4_pos (g i) := fun i => Classical.choose_spec (hg i)
  have hg_inj : Function.Injective g := fun i j hij =>
    ha_inj (by rw [hg_spec i, hg_spec j, hij])
  exact Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)

theorem f4_perm_of_a_spec (a : Fin 24 → Fin 4 → ℤ)
    (ha_inj : Function.Injective a)
    (ha_rng : ∀ v, v ∈ Set.range a ↔ (∀ i, 0 ≤ v i) ∧ (f4_B v v = 1 ∨ f4_B v v = 2))
    (i : Fin 24) : a i = f4_pos (f4_perm_of_a a ha_inj ha_rng i) := by
  dsimp only [f4_perm_of_a, Equiv.ofBijective_apply]
  exact Classical.choose_spec ((f4_pos_iff (a i)).mp ((ha_rng (a i)).mp ⟨i, rfl⟩))

def f4_rt48 (i : Fin 48) : Fin 4 → ℤ :=
  if h : i.val < 24 then f4_pos ⟨i.val, h⟩
  else -(f4_pos ⟨i.val - 24, by omega⟩)

def f4_neg48 (i : Fin 48) : Fin 48 :=
  if h : i.val < 24 then ⟨i.val + 24, by omega⟩ else ⟨i.val - 24, by omega⟩

def f4_rt52 (i : Fin 52) : Fin 4 → ℤ :=
  if h : i.val < 4 then 0 else f4_rt48 ⟨i.val - 4, by omega⟩

def f4_is_pos_vec (v : Fin 4 → ℤ) : Bool :=
  decide (0 ≤ v 0 ∧ 0 ≤ v 1 ∧ 0 ≤ v 2 ∧ 0 ≤ v 3) &&
  decide (f4_Bf v v = 1 ∨ f4_Bf v v = 2)

def f4_sum_idx (a b : Fin 48) : ℕ :=
  let v := f4_rt48 a + f4_rt48 b
  if f4_is_pos_vec v then (f4_find_pos v).val + 1
  else if f4_is_pos_vec (-v) then (f4_find_pos (-v)).val + 25
  else 0

def f4_N0_pos_packed (k : ℕ) : ℤ :=
  (ite (k<105)
  (ite (k<42)
  (ite (k<17)
  (ite (k<10) (ite (k<8) (ite (k<5) (ite (k=1) 1 0) (ite (k=5) 1 0)) (ite (k<9) (ite (k=8) 1 0) (ite (k=9) 1 0))) (ite (k<14) (ite (k<12) (ite (k=10) 2 0) (ite (k=12) 1 0)) (ite (k<15) (ite (k=14) 2 0) (ite (k=15) 1 0))))
  (ite (k<30) (ite (k<26) (ite (k<19) (ite (k=17) 2 0) (ite (k=19) 1 0)) (ite (k<29) (ite (k=26) 1 0) (ite (k=29) 2 0))) (ite (k<33) (ite (k<31) (ite (k=30) 1 0) (ite (k=31) 1 0)) (ite (k<35) (ite (k=33) 2 0) (ite (k<41) (ite (k=35) 1 0) (ite (k=41) 1 0))))))
  (ite (k<77)
  (ite (k<60) (ite (k<51) (ite (k<44) (ite (k=42) 1 0) (ite (k=44) 2 0)) (ite (k<52) (ite (k=51) 1 0) (ite (k=52) (-1) 0))) (ite (k<64) (ite (k<62) (ite (k=60) 1 0) (ite (k=62) 1 0)) (ite (k<69) (ite (k=64) 1 0) (ite (k=69) 1 0))))
  (ite (k<85) (ite (k<80) (ite (k<79) (ite (k=77) (-1) 0) (ite (k=79) (-1) 0)) (ite (k<82) (ite (k=80) (-1) 0) (ite (k=82) (-1) 0))) (ite (k<101) (ite (k<94) (ite (k=85) (-1) 0) (ite (k=94) 1 0)) (ite (k<102) (ite (k=101) 1 0) (ite (k<103) (ite (k=102) 1 0) (ite (k=103) 2 0)))))))
  (ite (k<182)
  (ite (k<136)
  (ite (k<115) (ite (k<111) (ite (k<107) (ite (k=105) 1 0) (ite (k=107) 2 0)) (ite (k<113) (ite (k=111) (-1) 0) (ite (k=113) (-1) 0))) (ite (k<131) (ite (k<129) (ite (k=115) (-2) 0) (ite (k=129) (-2) 0)) (ite (k<134) (ite (k=131) (-1) 0) (ite (k=134) 1 0))))
  (ite (k<157) (ite (k<152) (ite (k<140) (ite (k=136) 1 0) (ite (k=140) (-2) 0)) (ite (k<154) (ite (k=152) (-1) 0) (ite (k=154) (-1) 0))) (ite (k<177) (ite (k<165) (ite (k=157) (-1) 0) (ite (k=165) (-1) 0)) (ite (k<179) (ite (k=177) (-1) 0) (ite (k<180) (ite (k=179) (-2) 0) (ite (k=180) (-1) 0))))))
  (ite (k<251)
  (ite (k<210) (ite (k<203) (ite (k<187) (ite (k=182) (-1) 0) (ite (k=187) 2 0)) (ite (k<208) (ite (k=203) (-1) 0) (ite (k=208) 1 0))) (ite (k<229) (ite (k<226) (ite (k=210) 1 0) (ite (k=226) (-1) 0)) (ite (k<236) (ite (k=229) (-1) 0) (ite (k=236) 2 0))))
  (ite (k<301) (ite (k<257) (ite (k<254) (ite (k=251) (-1) 0) (ite (k=254) (-2) 0)) (ite (k<283) (ite (k=257) (-2) 0) (ite (k=283) (-2) 0))) (ite (k<327) (ite (k<306) (ite (k=301) (-1) 0) (ite (k=306) (-1) 0)) (ite (k<353) (ite (k=327) 1 0) (ite (k<376) (ite (k=353) 2 0) (ite (k=376) 1 0))))))))

def f4_N0_pos (u v : Fin 24) : ℤ :=
  if u.val < v.val then f4_N0_pos_packed (u.val * 24 + v.val)
  else if v.val < u.val then -f4_N0_pos_packed (v.val * 24 + u.val)
  else 0

def f4_N0 (a b : Fin 48) : ℤ :=
  if ha : a.val < 24 then
    if hb : b.val < 24 then f4_N0_pos ⟨a.val, ha⟩ ⟨b.val, hb⟩
    else
      let s := f4_sum_idx a b
      let ua : Fin 24 := ⟨a.val, ha⟩
      let my : Fin 24 := ⟨b.val - 24, by omega⟩
      if hs1 : 0 < s ∧ s ≤ 24 then
        (let w : Fin 24 := ⟨s - 1, by omega⟩; f4_N0_pos w my * f4_Bf (f4_pos w) (f4_pos w) / f4_Bf (f4_pos ua) (f4_pos ua))
      else if hs2 : 25 ≤ s ∧ s ≤ 48 then
        (let mz : Fin 24 := ⟨s - 25, by omega⟩; -(f4_N0_pos ua mz * f4_Bf (f4_pos mz) (f4_pos mz) / f4_Bf (f4_pos my) (f4_pos my)))
      else 0
  else
    if hb : b.val < 24 then
      let s := f4_sum_idx b a
      let ub : Fin 24 := ⟨b.val, hb⟩
      let mx : Fin 24 := ⟨a.val - 24, by omega⟩
      if hs1 : 0 < s ∧ s ≤ 24 then
        (let w : Fin 24 := ⟨s - 1, by omega⟩; -(f4_N0_pos w mx * f4_Bf (f4_pos w) (f4_pos w) / f4_Bf (f4_pos ub) (f4_pos ub)))
      else if hs2 : 25 ≤ s ∧ s ≤ 48 then
        (let mz : Fin 24 := ⟨s - 25, by omega⟩; f4_N0_pos ub mz * f4_Bf (f4_pos mz) (f4_pos mz) / f4_Bf (f4_pos mx) (f4_pos mx))
      else 0
    else -f4_N0_pos ⟨a.val - 24, by omega⟩ ⟨b.val - 24, by omega⟩

def f4_rk_c0 (k : ℕ) : ℕ :=
  (ite (k<142)
  (ite (k<59)
  (ite (k<34)
  (ite (k<14) (ite (k<9) (ite (k<5) 1 (ite (k<8) 1 1)) (ite (k<10) 1 (ite (k<12) 1 1))) (ite (k<19) (ite (k<15) 1 (ite (k<17) 1 1)) (ite (k<28) 1 (ite (k<31) 3 18))))
  (ite (k<42) (ite (k<38) (ite (k<35) 45 (ite (k<37) 50 90)) (ite (k<40) 95 (ite (k<41) 141 146))) (ite (k<53) (ite (k<44) 187 (ite (k<50) 245 1)) (ite (k<55) (ite (k<54) 1 1) (ite (k<57) 63 1)))))
  (ite (k<93)
  (ite (k<80) (ite (k<68) (ite (k<65) 114 (ite (k<66) 1 253)) (ite (k<76) 1 (ite (k<77) 2 8))) (ite (k<84) (ite (k<81) 23 (ite (k<82) 28 62)) (ite (k<91) (ite (k<86) 55 113) (ite (k<92) 192 252))))
  (ite (k<117) (ite (k<108) (ite (k<99) 286 (ite (k<100) 1 36)) (ite (k<110) 1 (ite (k<112) 166 200))) (ite (k<127) (ite (k<125) 1 (ite (k<126) 7 13)) (ite (k<137) (ite (k<135) 35 100) (ite (k<138) 165 199))))))
  (ite (k<226)
  (ite (k<184)
  (ite (k<166) (ite (k<152) (ite (k<149) 315 (ite (k<151) 42 75)) (ite (k<154) 87 (ite (k<157) 120 154))) (ite (k<179) (ite (k<174) 1 (ite (k<177) 12 41)) (ite (k<180) 74 (ite (k<182) 86 119))))
  (ite (k<203) (ite (k<198) (ite (k<191) 153 (ite (k<197) 350 69)) (ite (k<199) 81 (ite (k<201) 108 126))) (ite (k<211) (ite (k<207) 160 (ite (k<209) 218 259)) (ite (k<217) (ite (k<216) 294 6) (ite (k<223) 4 37)))))
  (ite (k<265)
  (ite (k<236) (ite (k<230) (ite (k<227) 68 (ite (k<229) 80 107)) (ite (k<232) 125 (ite (k<235) 159 217))) (ite (k<251) (ite (k<237) 258 (ite (k<249) 293 132)) (ite (k<256) (ite (k<254) 172 224) (ite (k<260) 265 323))))
  (ite (k<279) (ite (k<272) (ite (k<266) 11 (ite (k<271) 9 17)) (ite (k<273) 22 (ite (k<274) 43 70))) (ite (k<284) (ite (k<281) 131 (ite (k<283) 171 223)) (ite (k<296) (ite (k<286) 264 322) (ite (k<298) 138 178)))))))

def f4_rk_c1 (k : ℕ) : ℕ :=
  (ite (k<476)
  (ite (k<380)
  (ite (k<348)
  (ite (k<327) (ite (k<315) (ite (k<309) 206 (ite (k<314) 358 16)) (ite (k<321) 14 (ite (k<323) 27 82))) (ite (k<335) (ite (k<329) 137 (ite (k<330) 177 205)) (ite (k<345) 357 (ite (k<347) 184 212))))
  (ite (k<365) (ite (k<360) (ite (k<350) 230 (ite (k<355) 271 329)) (ite (k<362) 21 (ite (k<364) 32 34))) (ite (k<373) (ite (k<370) 19 (ite (k<371) 64 76)) (ite (k<378) (ite (k<377) 109 183) (ite (k<379) 211 229)))))
  (ite (k<442)
  (ite (k<413) (ite (k<400) (ite (k<382) 270 (ite (k<395) 328 236)) (ite (k<402) 300 (ite (k<409) 335 26))) (ite (k<423) (ite (k<418) 24 (ite (k<420) 44 88)) (ite (k<429) (ite (k<427) 139 235) (ite (k<430) 299 334))))
  (ite (k<462) (ite (k<457) (ite (k<445) 242 (ite (k<452) 277 364)) (ite (k<459) 31 (ite (k<461) 38 40))) (ite (k<470) (ite (k<467) 29 (ite (k<468) 49 54)) (ite (k<473) (ite (k<471) 127 133) (ite (k<475) 185 241))))))
  (ite (k<566)
  (ite (k<518)
  (ite (k<505) (ite (k<494) (ite (k<479) 276 (ite (k<491) 363 283)) (ite (k<497) 306 (ite (k<504) 341 48))) (ite (k<511) (ite (k<508) 59 (ite (k<509) 65 67)) (ite (k<512) 61 (ite (k<517) 46 89))))
  (ite (k<547) (ite (k<524) (ite (k<521) 121 (ite (k<523) 179 243)) (ite (k<525) 282 (ite (k<526) 305 340))) (ite (k<556) (ite (k<552) 370 (ite (k<555) 53 71)) (ite (k<559) (ite (k<558) 77 79) (ite (k<561) 73 51)))))
  (ite (k<614)
  (ite (k<575) (ite (k<570) (ite (k<568) 115 (ite (k<569) 161 173)) (ite (k<571) 213 (ite (k<572) 237 284))) (ite (k<601) (ite (k<589) 369 (ite (k<594) 312 376)) (ite (k<608) (ite (k<603) 58 83) (ite (k<609) 85 56))))
  (ite (k<648) (ite (k<621) (ite (k<615) 94 (ite (k<619) 99 231)) (ite (k<623) 311 (ite (k<639) 375 347))) (ite (k<658) (ite (k<652) 93 (ite (k<655) 104 106)) (ite (k<666) (ite (k<664) 91 155) (ite (k<668) 207 278)))))))

def f4_rk_c2 (k : ℕ) : ℕ :=
  (ite (k<862)
  (ite (k<763)
  (ite (k<713)
  (ite (k<700) (ite (k<696) (ite (k<670) 313 (ite (k<689) 346 382)) (ite (k<697) 98 (ite (k<699) 110 116))) (ite (k<707) (ite (k<705) 122 (ite (k<706) 124 118)) (ite (k<708) 112 (ite (k<712) 96 140))))
  (ite (k<746) (ite (k<717) (ite (k<715) 167 (ite (k<716) 225 272)) (ite (k<719) 307 (ite (k<736) 381 388))) (ite (k<752) (ite (k<749) 103 (ite (k<750) 128 134)) (ite (k<756) (ite (k<753) 136 130) (ite (k<761) 101 145)))))
  (ite (k<840)
  (ite (k<803) (ite (k<792) (ite (k<766) 219 (ite (k<767) 348 387)) (ite (k<795) 144 (ite (k<796) 150 156))) (ite (k<810) (ite (k<805) 158 (ite (k<806) 152 142)) (ite (k<813) (ite (k<812) 201 266) (ite (k<815) 301 389))))
  (ite (k<850) (ite (k<846) (ite (k<842) 149 (ite (k<845) 162 168)) (ite (k<847) 174 (ite (k<849) 180 182))) (ite (k<855) (ite (k<851) 176 (ite (k<854) 170 164)) (ite (k<859) (ite (k<858) 147 186) (ite (k<860) 191 260))))))
  (ite (k<956)
  (ite (k<911)
  (ite (k<899) (ite (k<890) (ite (k<863) 342 (ite (k<888) 383 190)) (ite (k<894) 196 (ite (k<895) 202 208))) (ite (k<905) (ite (k<901) 210 (ite (k<904) 204 198)) (ite (k<908) 188 (ite (k<910) 254 336))))
  (ite (k<945) (ite (k<941) (ite (k<937) 377 (ite (k<940) 195 214)) (ite (k<943) 220 (ite (k<944) 226 232))) (ite (k<948) (ite (k<946) 238 (ite (k<947) 240 234)) (ite (k<951) (ite (k<950) 228 222) (ite (k<953) 216 193)))))
  (ite (k<998)
  (ite (k<988) (ite (k<959) (ite (k<957) 244 (ite (k<958) 295 330)) (ite (k<984) 371 (ite (k<985) 248 249))) (ite (k<993) (ite (k<989) 255 (ite (k<991) 261 267)) (ite (k<995) (ite (k<994) 273 279) (ite (k<997) 281 275))))
  (ite (k<1006) (ite (k<1002) (ite (k<1000) 269 (ite (k<1001) 263 257)) (ite (k<1003) 251 (ite (k<1005) 246 285))) (ite (k<1036) (ite (k<1007) 324 (ite (k<1033) 365 289)) (ite (k<1042) (ite (k<1040) 290 296) (ite (k<1044) 302 308)))))))

def f4_rk_c3 (k : ℕ) : ℕ :=
  (ite (k<1242)
  (ite (k<1142)
  (ite (k<1093)
  (ite (k<1055) (ite (k<1051) (ite (k<1046) 310 (ite (k<1048) 304 298)) (ite (k<1052) 292 (ite (k<1054) 287 314))) (ite (k<1087) (ite (k<1082) 359 (ite (k<1085) 318 319)) (ite (k<1088) 325 (ite (k<1090) 331 337))))
  (ite (k<1101) (ite (k<1098) (ite (k<1095) 343 (ite (k<1097) 345 339)) (ite (k<1099) 333 (ite (k<1100) 327 321))) (ite (k<1134) (ite (k<1103) 316 (ite (k<1131) 349 353)) (ite (k<1139) (ite (k<1137) 354 360) (ite (k<1140) 366 372)))))
  (ite (k<1186)
  (ite (k<1148) (ite (k<1145) (ite (k<1143) 378 (ite (k<1144) 384 386)) (ite (k<1146) 380 (ite (k<1147) 374 368))) (ite (k<1177) (ite (k<1149) 362 (ite (k<1150) 356 351)) (ite (k<1184) (ite (k<1181) 5 20) (ite (k<1185) 47 52))))
  (ite (k<1226) (ite (k<1191) (ite (k<1188) 92 (ite (k<1190) 97 143)) (ite (k<1193) 148 (ite (k<1195) 189 247))) (ite (k<1231) (ite (k<1229) 10 (ite (k<1230) 25 30)) (ite (k<1235) (ite (k<1233) 60 57) (ite (k<1241) 111 194))))))
  (ite (k<1432)
  (ite (k<1333)
  (ite (k<1288) (ite (k<1276) (ite (k<1244) 250 (ite (k<1275) 288 15)) (ite (k<1284) 33 (ite (k<1286) 102 163))) (ite (k<1327) (ite (k<1293) 197 (ite (k<1325) 317 39)) (ite (k<1328) 72 (ite (k<1330) 84 117))))
  (ite (k<1379) (ite (k<1374) (ite (k<1342) 151 (ite (k<1373) 352 66)) (ite (k<1375) 78 (ite (k<1377) 105 123))) (ite (k<1387) (ite (k<1383) 157 (ite (k<1385) 215 256)) (ite (k<1427) (ite (k<1425) 291 129) (ite (k<1430) 169 221)))))
  (ite (k<1578)
  (ite (k<1521) (ite (k<1474) (ite (k<1436) 262 (ite (k<1472) 320 135)) (ite (k<1477) 175 (ite (k<1485) 203 355))) (ite (k<1526) (ite (k<1523) 181 (ite (k<1524) 209 227)) (ite (k<1571) (ite (k<1531) 268 326) (ite (k<1576) 233 297))))
  (ite (k<1673) (ite (k<1628) (ite (k<1618) 332 (ite (k<1621) 239 274)) (ite (k<1667) 361 (ite (k<1670) 280 303))) (ite (k<1770) (ite (k<1723) 338 (ite (k<1765) 367 309)) (ite (k<1865) (ite (k<1815) 373 344) (ite (k<1912) 379 385)))))))

def f4_pair_rank_sym (k : ℕ) : ℕ :=
  if k < 301 then f4_rk_c0 k
  else if k < 669 then f4_rk_c1 k
  else if k < 1045 then f4_rk_c2 k
  else f4_rk_c3 k

def f4_pair_rank (a b : Fin 48) : ℕ :=
  if f4_sum_idx a b = 0 then 0
  else if a.val ≤ b.val then f4_pair_rank_sym (a.val * 48 + b.val)
  else f4_pair_rank_sym (b.val * 48 + a.val)

def f4_br_base (i j l : Fin 52) : ℤ :=
  if hi : i.val < 4 then
    if j.val < 4 then 0
    else if l = j then
      (let v := f4_rt52 j; let q : Fin 4 := ⟨i.val, hi⟩; (f4_Bf v (f4_e q) + f4_Bf (f4_e q) v) / f4_len q)
    else 0
  else if hj : j.val < 4 then
    if l = i then
      (let u := f4_rt52 i; let q : Fin 4 := ⟨j.val, hj⟩; -((f4_Bf u (f4_e q) + f4_Bf (f4_e q) u) / f4_len q))
    else 0
  else
    let a : Fin 48 := ⟨i.val - 4, by omega⟩
    let b : Fin 48 := ⟨j.val - 4, by omega⟩
    if b = f4_neg48 a then
      if hl : l.val < 4 then
        (let u := f4_rt48 a; let q : Fin 4 := ⟨l.val, hl⟩; u q * f4_len q / f4_Bf u u)
      else 0
    else 0

def f4_mk_br (Nfn : Fin 48 → Fin 48 → ℤ) (i j l : Fin 52) : ℤ :=
  if h : 4 ≤ i.val ∧ 4 ≤ j.val then
    let a : Fin 48 := ⟨i.val - 4, by omega⟩
    let b : Fin 48 := ⟨j.val - 4, by omega⟩
    if b ≠ f4_neg48 a ∧ f4_sum_idx a b > 0 ∧ l.val = f4_sum_idx a b + 3 then Nfn a b
    else f4_br_base i j l
  else f4_br_base i j l

def f4_br52 : Fin 52 → Fin 52 → Fin 52 → ℤ := f4_mk_br f4_N0

def f4_sched_p0 (k : ℕ) : ℕ :=
  (ite (k<48)
  (ite (k<24)
  (ite (k<12)
  (ite (k<6) (ite (k<3) (ite (k<1) 0x1c0610e00a0144 (ite (k<2) 0x7200df0a0144 0x1912002111d144)) (ite (k<4) 0x1865f0e009c748 (ite (k<5) 0x46210df09c748 0x1d0a10a0061185))) (ite (k<9) (ite (k<7) 0x176009f061185 (ite (k<8) 0x1a16002115e185 0x1969f0a005d789)) (ite (k<10) 0x566209f05d789 (ite (k<11) 0x1e0e10600221c6 0x27a005f0221c6))))
  (ite (k<18) (ite (k<15) (ite (k<13) 0x1b1a002119f1c6 (ite (k<14) 0x1a6df06001e7ca 0x66a105f01e7ca)) (ite (k<16) 0x1f1620e0063244 (ite (k<17) 0x7e00df063244 0x1d1e0021121244))) (ite (k<21) (ite (k<19) 0x1875e0e005c84b (ite (k<20) 0x76220df05c84b 0x2016209f064245)) (ite (k<22) 0x182009f064245 (ite (k<23) 0x1d220021161245 0x1975e0a105d84c)))))
  (ite (k<36)
  (ite (k<30) (ite (k<27) (ite (k<25) 0x866109f05d84c (ite (k<26) 0x211a10a0025285 0x186009f025285)) (ite (k<28) 0x1e260021162285 (ite (k<29) 0x1979f0a001d88d 0x966209f01d88d))) (ite (k<33) (ite (k<31) 0x1a1e002121e244 (ite (k<32) 0x1c69f0a006078b 0x772209f06078b)) (ite (k<34) 0x27e002180685c (ite (k<35) 0x40a10a00481a3 0x1f11e0a10481a3))))
  (ite (k<42) (ite (k<39) (ite (k<37) 0x1b26002125f285 (ite (k<38) 0x1d6df0600217cd 0x976205e0217cd)) (ite (k<40) 0x386002184789d (ite (k<41) 0x50e10600091e5 0x2115e0620091e5))) (ite (k<45) (ite (k<43) 0x222210e0066304 (ite (k<44) 0x8a00df066304 0x202a0021124304)) (ite (k<46) 0x1881f0e005c90e (ite (k<47) 0xa6220df05c90e 0x232620e0027344))))))
  (ite (k<72)
  (ite (k<60)
  (ite (k<54) (ite (k<51) (ite (k<49) 0x8e00df027344 (ite (k<50) 0x212e0021125344 0x1885e0e001c94f)) (ite (k<52) 0xb6220df01c94f (ite (k<53) 0x2426209f028345 0x192009f028345))) (ite (k<57) (ite (k<55) 0x21320021165345 (ite (k<56) 0x1985e0a101d950 0xc66109f01d950)) (ite (k<58) 0x192a00212dd304 (ite (k<59) 0x1f6600a106374e 0xa7e209e06374e))))
  (ite (k<66) (ite (k<63) (ite (k<61) 0x18a00218c591c (ite (k<62) 0x706009f04b166 0x221de0a204b166)) (ite (k<64) 0x1c2a0021260304 (ite (k<65) 0x1d7200a106180e 0xa76209e06180e))) (ite (k<69) (ite (k<67) 0x48a002184891c (ite (k<68) 0x512009f049226 0x2215e0a2049226)) (ite (k<70) 0x1b2e00212df344 (ite (k<71) 0x1f6df0600237cf 0xb7e205e0237cf)))))
  (ite (k<84)
  (ite (k<78) (ite (k<75) (ite (k<73) 0x38e00218c795c (ite (k<74) 0x70e106000b1e7 0x231de06200b1e7)) (ite (k<76) 0x1c2e00212a0344 (ite (k<77) 0x1e7200a102280f 0xb7a209f02280f))) (ite (k<81) (ite (k<79) 0x48e002188895c (ite (k<80) 0x612009f00a227 0x2319e0a100a227)) (ite (k<82) 0x1b32002131f345 (ite (k<83) 0x206df0600247d0 0xc82105f0247d0))))
  (ite (k<90) (ite (k<87) (ite (k<85) 0x392002190795d (ite (k<86) 0x80e106000c1e8 0x2421f06100c1e8)) (ite (k<88) 0x252a20df069384 (ite (k<89) 0x9600df069384 0x22360021126384))) (ite (k<93) (ite (k<91) 0x1889e0e105c991 (ite (k<92) 0xd6210df05c991 0x263210e002a404)) (ite (k<95) (ite (k<94) 0x9a00df02a404 0x243a0021128404) (ite (k<96) 0x1891f0e001ca12 0xe6220df01ca12)))))))

def f4_sched_p1 (k : ℕ) : ℕ :=
  (ite (k<145)
  (ite (k<121)
  (ite (k<109)
  (ite (k<103) (ite (k<100) (ite (k<98) 0x2732105f02b406 (ite (k<99) 0x29e005f02b406 0x243e00211a8406)) (ite (k<101) 0x1a91f06101ea13 (ite (k<102) 0xf6a105e01ea13 0x1c3600212e0384))) (ite (k<106) (ite (k<104) 0x1f7200a1063811 (ite (k<105) 0xd7e109f063811 0x49600218c899c)) (ite (k<107) 0x712009f04b229 (ite (k<108) 0x251df0a104b229 0x193a00213dd404))))
  (ite (k<115) (ite (k<112) (ite (k<110) 0x236600a1027752 (ite (k<111) 0xe8e209e027752 0x19a00219c5a1c)) (ite (k<113) 0xb06009f00f16a (ite (k<114) 0x262de0a200f16a 0x1b3a002139f404))) (ite (k<118) (ite (k<116) 0x226df0600267d2 (ite (k<117) 0xe8a205e0267d2 0x39a0021987a1c)) (ite (k<119) 0xa0e106000e1ea (ite (k<120) 0x2629e06200e1ea 0x1c3a0021360404)))))
  (ite (k<133)
  (ite (k<127) (ite (k<124) (ite (k<122) 0x217200a1025812 (ite (k<123) 0xe86209e025812 0x49a0021948a1c)) (ite (k<125) 0x912009f00d22a (ite (k<126) 0x2625e0a200d22a 0x1d3e0021361406))) (ite (k<130) (ite (k<128) 0x21760062025853 (ite (k<129) 0xf86105e025853 0x59e0021949a1e)) (ite (k<131) 0x916005e00d26b (ite (k<132) 0x2725f06200d26b 0x1e3e0021322406))))
  (ite (k<139) (ite (k<136) (ite (k<134) 0x2079f061024893 (ite (k<135) 0xf82105e024893 0x69e002190aa1e)) (ite (k<137) 0x81a105f00c2ab (ite (k<138) 0x2721f06200c2ab 0x283a20df02c484))) (ite (k<142) (ite (k<140) 0xa200df02c484 (ite (k<141) 0x2642002112a484 0x1899e0e101ca94)) (ite (k<143) 0x106210df01ca94 (ite (k<144) 0x293e10e002d4c4 0xa600df02d4c4))))))
  (ite (k<169)
  (ite (k<157)
  (ite (k<151) (ite (k<148) (ite (k<146) 0x2746002112b4c4 (ite (k<147) 0x189df0e001cad5 0x116220df01cad5)) (ite (k<149) 0x1b42002145f484 (ite (k<150) 0x256df0600297d4 0x1096105f0297d4))) (ite (k<154) (ite (k<152) 0x3a20021a47a9c (ite (k<153) 0xd0e10600111ec 0x2835f0610111ec)) (ite (k<155) 0x1c4200213e0484 (ite (k<156) 0x237200a1027814 0x108e109f027814))))
  (ite (k<163) (ite (k<160) (ite (k<158) 0x4a200219c8a9c (ite (k<159) 0xb12009f00f22c 0x282df0a100f22c)) (ite (k<161) 0x1a46002149e4c4 (ite (k<162) 0x266a006102a795 0x119a205c02a795))) (ite (k<166) (ite (k<164) 0x2a60021a86adc (ite (k<165) 0xe0a005f0121ad 0x2939e0640121ad)) (ite (k<167) 0x1d4600213e14c4 (ite (k<168) 0x23760062027855 0x118e205c027855)))))
  (ite (k<181)
  (ite (k<175) (ite (k<172) (ite (k<170) 0x5a600219c9adc (ite (k<171) 0xb16005e00f26d 0x292de06400f26d)) (ite (k<173) 0x1e4600213a24c4 (ite (k<174) 0x2279f061026895 0x118a205c026895))) (ite (k<178) (ite (k<176) 0x6a6002198aadc (ite (k<177) 0xa1a105f00e2ad 0x2929e06400e2ad)) (ite (k<179) 0x1f4600213634c4 (ite (k<180) 0x217e00620258d5 0x1186205c0258d5))))
  (ite (k<187) (ite (k<184) (ite (k<182) 0x7a6002194badc (ite (k<183) 0x91e005e00d2ed 0x2925e06400d2ed)) (ite (k<185) 0x2a4620df02e544 (ite (k<186) 0xaa00df02e544 0x294a002112d544))) (ite (k<190) (ite (k<188) 0x18a5e0e101cb56 (ite (k<189) 0x126210df01cb56 0x2b46209e02f545)) (ite (k<192) (ite (k<191) 0x1ae009f02f545 0x294e002116d545) (ite (k<193) 0x19a5e0a201db57 0x1366209d01db57)))))))

def f4_sched_p2 (k : ℕ) : ℕ :=
  (ite (k<242)
  (ite (k<218)
  (ite (k<206)
  (ite (k<200) (ite (k<197) (ite (k<195) 0x1a4a002151e544 (ite (k<196) 0x286a006102c796 0x12a2105e02c796)) (ite (k<198) 0x2aa0021b06b5c (ite (k<199) 0x100a005f0141ae 0x2a41f0620141ae))) (ite (k<203) (ite (k<201) 0x1e4a0021462544 (ite (k<202) 0x2579f061029896 0x1296105e029896)) (ite (k<204) 0x6aa0021a4ab5c (ite (k<205) 0xd1a105f0112ae 0x2a35f0620112ae))))
  (ite (k<212) (ite (k<209) (ite (k<207) 0x1f4a00213e3544 (ite (k<208) 0x237e00620278d6 0x128e105e0278d6)) (ite (k<210) 0x7aa00219cbb5c (ite (k<211) 0xb1e005e00f2ee 0x2a2df06200f2ee))) (ite (k<215) (ite (k<213) 0x1c4e00214e0545 (ite (k<214) 0x277200a102b817 0x139e209d02b817)) (ite (k<216) 0x4ae0021ac8b5d (ite (k<217) 0xf12009f01322f 0x2b3de0a301322f)))))
  (ite (k<230)
  (ite (k<224) (ite (k<221) (ite (k<219) 0x1d4e00214a1545 (ite (k<220) 0x2676006202a857 0x139a205c02a857)) (ite (k<222) 0x5ae0021a89b5d (ite (k<223) 0xe16005e01226f 0x2b39e06401226f))) (ite (k<227) (ite (k<225) 0x1f4e0021423545 (ite (k<226) 0x247e00620288d7 0x1392205c0288d7)) (ite (k<228) 0x7ae0021a0bb5d (ite (k<229) 0xc1e005e0102ef 0x2b31e0640102ef))))
  (ite (k<236) (ite (k<233) (ite (k<231) 0x204e00213e4545 (ite (k<232) 0x23820061027917 0x138e205c027917)) (ite (k<234) 0x8ae00219ccb5d (ite (k<235) 0xb22005f00f32f 0x2b2de06400f32f))) (ite (k<239) (ite (k<237) 0x214e00213a5545 (ite (k<238) 0x2285e062026957 0x138a205c026957)) (ite (k<240) 0x9ae002198db5d (ite (k<241) 0xa26205e00e36f 0x2b29e06400e36f))))))
  (ite (k<266)
  (ite (k<254)
  (ite (k<248) (ite (k<245) (ite (k<243) 0x2c4e20df0305c4 (ite (k<244) 0xb200df0305c4 0x2b52002112f5c4)) (ite (k<246) 0x18ade0e101cbd8 (ite (k<247) 0x146220de01cbd8 0x1952002159d5c4))) (ite (k<251) (ite (k<249) 0x2a6600a102e758 (ite (k<250) 0x14aa209d02e758 0x1b20021b85bdc)) (ite (k<252) 0x1206009f016170 (ite (k<253) 0x2c49e0a3016170 0x1c5200215605c4))))
  (ite (k<260) (ite (k<257) (ite (k<255) 0x297200a102d818 (ite (k<256) 0x14a6209d02d818 0x4b20021b48bdc)) (ite (k<258) 0x1112009f015230 (ite (k<259) 0x2c45e0a3015230 0x1d5200215215c4))) (ite (k<263) (ite (k<261) 0x2876006202c858 (ite (k<262) 0x14a2205c02c858 0x5b20021b09bdc)) (ite (k<264) 0x1016005e014270 (ite (k<265) 0x2c41e064014270 0x1f5200214a35c4)))))
  (ite (k<278)
  (ite (k<272) (ite (k<269) (ite (k<267) 0x267e006202a8d8 (ite (k<268) 0x149a205c02a8d8 0x7b20021a8bbdc)) (ite (k<270) 0xe1e005e0122f0 (ite (k<271) 0x2c39e0640122f0 0x215200214655c4))) (ite (k<275) (ite (k<273) 0x2585e062029958 (ite (k<274) 0x1496205c029958 0x9b20021a4dbdc)) (ite (k<276) 0xd26205e011370 (ite (k<277) 0x2c35e064011370 0x225200213e65c4))))
  (ite (k<284) (ite (k<281) (ite (k<279) 0x238a0062027998 (ite (k<280) 0x148e205c027998 0xab200219cebdc)) (ite (k<282) 0xb2a005e00f3b0 (ite (k<283) 0x2c2de06400f3b0 0x2d52209d031605))) (ite (k<287) (ite (k<285) 0x1b6009f031605 (ite (k<286) 0x2c560021170605 0x19b1e0a301dc19)) (ite (k<289) (ite (k<288) 0x1566109e01dc19 0x1c5600215e0605) (ite (k<290) 0x2b7200a102f819 0x15ae109e02f819)))))))

def f4_sched_p3 (k : ℕ) : ℕ :=
  (ite (k<339)
  (ite (k<315)
  (ite (k<303)
  (ite (k<297) (ite (k<294) (ite (k<292) 0x4b60021bc8c1d (ite (k<293) 0x1312009f017231 0x2d4df0a2017231)) (ite (k<295) 0x20560021524605 (ite (k<296) 0x2882006102c919 0x15a2105e02c919))) (ite (k<300) (ite (k<298) 0x8b60021b0cc1d (ite (k<299) 0x1022005f014331 0x2d41f062014331)) (ite (k<301) 0x225600214a6605 (ite (k<302) 0x268a006202a999 0x159a105e02a999))))
  (ite (k<309) (ite (k<306) (ite (k<304) 0xab60021a8ec1d (ite (k<305) 0xe2a005e0123b1 0x2d39f0620123b1)) (ite (k<307) 0x24560021468605 (ite (k<308) 0x2591f061029a19 0x1596105e029a19))) (ite (k<312) (ite (k<310) 0xcb60021a50c1d (ite (k<311) 0xd32105f011431 0x2d35f062011431)) (ite (k<313) 0x2e56105e032646 (ite (k<314) 0x2ba005f032646 0x2d5a00211b1646)))))
  (ite (k<327)
  (ite (k<321) (ite (k<318) (ite (k<316) 0x1ab5f06201ec5a (ite (k<317) 0x166a105d01ec5a 0x1d5a0021621646)) (ite (k<319) 0x2c76006203085a (ite (k<320) 0x16b2105d03085a 0x5ba0021c09c5e))) (ite (k<324) (ite (k<322) 0x1416005e018272 (ite (k<323) 0x2e51f063018272 0x1f5a00215e3646)) (ite (k<325) 0x2b7e006202f8da (ite (k<326) 0x16ae105d02f8da 0x7ba0021bcbc5e))))
  (ite (k<333) (ite (k<330) (ite (k<328) 0x131e005e0172f2 (ite (k<329) 0x2e4df0630172f2 0x205a00215a4646)) (ite (k<331) 0x2a82006102e91a (ite (k<332) 0x16aa105d02e91a 0x8ba0021b8cc5e))) (ite (k<336) (ite (k<334) 0x1222005f016332 (ite (k<335) 0x2e49f063016332 0x225a0021566646)) (ite (k<337) 0x298a006202d99a (ite (k<338) 0x16a6105d02d99a 0xaba0021b4ec5e))))))
  (ite (k<363)
  (ite (k<351)
  (ite (k<345) (ite (k<342) (ite (k<340) 0x112a005e0153b2 (ite (k<341) 0x2e45f0630153b2 0x255a00214e9646)) (ite (k<343) 0x2796006102ba5a (ite (k<344) 0x169e105d02ba5a 0xdba0021ad1c5e))) (ite (k<348) (ite (k<346) 0xf36005f013472 (ite (k<347) 0x2e3df063013472 0x2f5a105d033687)) (ite (k<349) 0x3be1060033687 (ite (k<350) 0x2e5e00211f2687 0x1bb9f06301fc9b))))
  (ite (k<357) (ite (k<354) (ite (k<352) 0x176e205d01fc9b (ite (k<353) 0x1e5e0021662687 0x2d79f06103189b)) (ite (k<355) 0x17b6205d03189b (ite (k<356) 0x6be0021c4ac9f 0x151a105f0192b3))) (ite (k<360) (ite (k<358) 0x2f55e0630192b3 (ite (k<359) 0x215e0021625687 0x2c85e06203095b)) (ite (k<361) 0x17b2205d03095b (ite (k<362) 0x9be0021c0dc9f 0x1426205e018373)))))
  (ite (k<375)
  (ite (k<369) (ite (k<366) (ite (k<364) 0x2f51e063018373 (ite (k<365) 0x235e00215e7687 0x2b8de06202f9db)) (ite (k<367) 0x17ae205d02f9db (ite (k<368) 0xbbe0021bcfc9f 0x132e205e0173f3))) (ite (k<372) (ite (k<370) 0x2f4de0630173f3 (ite (k<371) 0x245e00215a8687 0x2a91f06102ea1b)) (ite (k<373) 0x17aa205d02ea1b (ite (k<374) 0xcbe0021b90c9f 0x1232105f016433))))
  (ite (k<381) (ite (k<378) (ite (k<376) 0x2f49e063016433 (ite (k<377) 0x265e002156a687 0x2999e06202da9b)) (ite (k<379) 0x17a6205d02da9b (ite (k<380) 0xebe0021b52c9f 0x113a205e0154b3))) (ite (k<384) (ite (k<382) 0x2f45e0630154b3 (ite (k<383) 0x275e002152b687 0x289df06202cadb)) (ite (k<386) (ite (k<385) 0x17a2205d02cadb 0xfbe0021b13c9f) (ite (k<387) 0x103e105e0144f3 0x2f41e0630144f3)))))))

def f4_sched_packed (s : Fin 388) : ℕ :=
  if s.val < 97 then f4_sched_p0 s.val
  else if s.val < 194 then f4_sched_p1 s.val
  else if s.val < 291 then f4_sched_p2 s.val
  else f4_sched_p3 s.val

def f4_sched (s : Fin 388) :
    Fin 52 × Fin 52 × Fin 52 × Fin 52 × ℤ × Fin 52 × ℤ × Fin 48 × Fin 48 :=
  let p := f4_sched_packed s
  (⟨(p % 64) % 52, Nat.mod_lt _ (by decide)⟩,
   ⟨((p / 64) % 64) % 52, Nat.mod_lt _ (by decide)⟩,
   ⟨((p / 4096) % 64) % 52, Nat.mod_lt _ (by decide)⟩,
   ⟨((p / 262144) % 64) % 52, Nat.mod_lt _ (by decide)⟩,
   (((p / 16777216) % 64 : ℕ) : ℤ) - 32,
   ⟨((p / 1073741824) % 64) % 52, Nat.mod_lt _ (by decide)⟩,
   (((p / 68719476736) % 64 : ℕ) : ℤ) - 32,
   ⟨((p / 4398046511104) % 64) % 48, Nat.mod_lt _ (by decide)⟩,
   ⟨((p / 281474976710656) % 64) % 48, Nat.mod_lt _ (by decide)⟩)

def f4_factor_kind (rk : ℕ) (tu tv : Fin 48) (x y m : Fin 52) : Bool × ℤ × ℤ :=
  if h : 4 ≤ x.val ∧ 4 ≤ y.val then
    let a : Fin 48 := ⟨x.val - 4, by omega⟩
    let b : Fin 48 := ⟨y.val - 4, by omega⟩
    if b ≠ f4_neg48 a ∧ f4_sum_idx a b > 0 ∧ m.val = f4_sum_idx a b + 3 then
      if a = tu ∧ b = tv then (true, 1, 0)
      else if a = tv ∧ b = tu then (true, -1, 0)
      else if 0 < f4_pair_rank a b ∧ f4_pair_rank a b < rk then (true, 0, f4_N0 a b)
      else (false, 0, 0)
    else (true, 0, f4_br_base x y m)
  else (true, 0, f4_br_base x y m)

theorem f4_factor_kind_spec (Nfn : Fin 48 → Fin 48 → ℤ)
    (hanti : ∀ a b, f4_sum_idx a b > 0 → Nfn a b = -Nfn b a)
    (rk : ℕ) (hknown : ∀ a b, 0 < f4_pair_rank a b → f4_pair_rank a b < rk → Nfn a b = f4_N0 a b)
    (tu tv : Fin 48) (htvtu : f4_sum_idx tv tu > 0) (x y m : Fin 52) :
    let res := f4_factor_kind rk tu tv x y m
    res.1 = true → f4_mk_br Nfn x y m = res.2.1 * Nfn tu tv + res.2.2 := by
  dsimp only [f4_factor_kind, f4_mk_br]
  split_ifs with h1 h2 h3 h4 h5
  · intro _; rw [h3.1, h3.2]; ring
  · intro _; have ha := hanti tv tu htvtu; rw [h4.1, h4.2, ha]; ring
  · intro _; rw [hknown _ _ h5.1 h5.2]; ring
  · intro hf; cases hf
  · intro _; ring
  · intro _; ring

def f4_lin_factor (rk : ℕ) (tu tv : Fin 48) (c1 : ℤ) (r1 : Fin 52) (c2 : ℤ) (r2 : Fin 52)
    (m z : Fin 52) : Bool × ℤ × ℤ :=
  let g1 := f4_factor_kind rk tu tv m z r1
  let g2 := f4_factor_kind rk tu tv m z r2
  if c1 = 0 then
    if c2 = 0 then (true, 0, 0) else (g2.1, c2 * g2.2.1, c2 * g2.2.2)
  else if c2 = 0 then (g1.1, c1 * g1.2.1, c1 * g1.2.2)
  else if g1.1 && g2.1 then (true, c1 * g1.2.1 + c2 * g2.2.1, c1 * g1.2.2 + c2 * g2.2.2)
  else (false, 0, 0)

theorem f4_lin_factor_spec (Nfn : Fin 48 → Fin 48 → ℤ)
    (hanti : ∀ a b, f4_sum_idx a b > 0 → Nfn a b = -Nfn b a)
    (rk : ℕ) (hknown : ∀ a b, 0 < f4_pair_rank a b → f4_pair_rank a b < rk → Nfn a b = f4_N0 a b)
    (tu tv : Fin 48) (htvtu : f4_sum_idx tv tu > 0)
    (c1 : ℤ) (r1 : Fin 52) (c2 : ℤ) (r2 : Fin 52) (m z : Fin 52) :
    let res := f4_lin_factor rk tu tv c1 r1 c2 r2 m z
    res.1 = true →
      c1 * f4_mk_br Nfn m z r1 + c2 * f4_mk_br Nfn m z r2 = res.2.1 * Nfn tu tv + res.2.2 := by
  dsimp only [f4_lin_factor]
  have s1 := f4_factor_kind_spec Nfn hanti rk hknown tu tv htvtu m z r1
  have s2 := f4_factor_kind_spec Nfn hanti rk hknown tu tv htvtu m z r2
  split_ifs with hc1 hc2 hc2' hg12
  · intro _; rw [hc1, hc2]; ring
  · intro h; rw [hc1, s2 h]; ring
  · intro h; rw [hc2', s1 h]; ring
  · intro _; rw [Bool.and_eq_true] at hg12; rw [s1 hg12.1, s2 hg12.2]; ring
  · intro h; cases h

def f4_prod_decomp (rk : ℕ) (tu tv : Fin 48) (c1 : ℤ) (r1 : Fin 52) (c2 : ℤ) (r2 : Fin 52)
    (x y m z : Fin 52) : Bool × ℤ × ℤ :=
  let f1 := f4_factor_kind rk tu tv x y m
  let f2 := f4_lin_factor rk tu tv c1 r1 c2 r2 m z
  if f1.1 && decide (f1.2.1 = 0 ∧ f1.2.2 = 0) then (true, 0, 0)
  else if f2.1 && decide (f2.2.1 = 0 ∧ f2.2.2 = 0) then (true, 0, 0)
  else if f1.1 && f2.1 then
    if f1.2.1 ≠ 0 ∧ f2.2.1 ≠ 0 then (false, 0, 0)
    else (true, f1.2.1 * f2.2.2 + f1.2.2 * f2.2.1, f1.2.2 * f2.2.2)
  else (false, 0, 0)

theorem f4_prod_decomp_spec (Nfn : Fin 48 → Fin 48 → ℤ)
    (hanti : ∀ a b, f4_sum_idx a b > 0 → Nfn a b = -Nfn b a)
    (rk : ℕ) (hknown : ∀ a b, 0 < f4_pair_rank a b → f4_pair_rank a b < rk → Nfn a b = f4_N0 a b)
    (tu tv : Fin 48) (htvtu : f4_sum_idx tv tu > 0)
    (c1 : ℤ) (r1 : Fin 52) (c2 : ℤ) (r2 : Fin 52) (x y m z : Fin 52) :
    let res := f4_prod_decomp rk tu tv c1 r1 c2 r2 x y m z
    res.1 = true →
      c1 * (f4_mk_br Nfn x y m * f4_mk_br Nfn m z r1) +
      c2 * (f4_mk_br Nfn x y m * f4_mk_br Nfn m z r2) = res.2.1 * Nfn tu tv + res.2.2 := by
  dsimp only [f4_prod_decomp]
  have s1 := f4_factor_kind_spec Nfn hanti rk hknown tu tv htvtu x y m
  have s2 := f4_lin_factor_spec Nfn hanti rk hknown tu tv htvtu c1 r1 c2 r2 m z
  have hfactor : c1 * (f4_mk_br Nfn x y m * f4_mk_br Nfn m z r1) +
      c2 * (f4_mk_br Nfn x y m * f4_mk_br Nfn m z r2) =
      f4_mk_br Nfn x y m * (c1 * f4_mk_br Nfn m z r1 + c2 * f4_mk_br Nfn m z r2) := by ring
  rw [hfactor]
  split_ifs with hz1 hz2 h12 hquad
  · intro _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz1
    rw [s1 hz1.1, hz1.2.1, hz1.2.2]; ring
  · intro _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz2
    rw [s2 hz2.1, hz2.2.1, hz2.2.2]; ring
  · intro h; cases h
  · intro _
    rw [Bool.and_eq_true] at h12
    rw [s1 h12.1, s2 h12.2]
    by_cases hc1 : (f4_factor_kind rk tu tv x y m).2.1 = 0
    · rw [hc1]; ring
    · have hc2 : (f4_lin_factor rk tu tv c1 r1 c2 r2 m z).2.1 = 0 := by
        by_contra hne; exact hquad ⟨hc1, hne⟩
      rw [hc2]; ring
  · intro h; cases h

def f4_term_decomp (rk : ℕ) (tu tv : Fin 48) (c1 : ℤ) (r1 : Fin 52) (c2 : ℤ) (r2 : Fin 52)
    (i j l m : Fin 52) : Bool × ℤ × ℤ :=
  let p1 := f4_prod_decomp rk tu tv c1 r1 c2 r2 i j m l
  let p2 := f4_prod_decomp rk tu tv c1 r1 c2 r2 j l m i
  let p3 := f4_prod_decomp rk tu tv c1 r1 c2 r2 l i m j
  if p1.1 && p2.1 && p3.1 then
    (true, p1.2.1 + p2.2.1 + p3.2.1, p1.2.2 + p2.2.2 + p3.2.2)
  else (false, 0, 0)

def f4_pair_merge : List (Bool × ℤ × ℤ) → List (Bool × ℤ × ℤ)
  | x :: y :: rest =>
      (if x.1 && y.1 then (true, x.2.1 + y.2.1, x.2.2 + y.2.2) else (false, 0, 0)) ::
        f4_pair_merge rest
  | xs => xs

theorem f4_pair_merge_spec (X : ℤ) :
    ∀ L : List (Bool × ℤ × ℤ),
      (∀ q ∈ f4_pair_merge L, q.1 = true) →
      (∀ p ∈ L, p.1 = true) ∧
      (L.map (fun p => p.2.1 * X + p.2.2)).sum =
        ((f4_pair_merge L).map (fun q => q.2.1 * X + q.2.2)).sum
  | [] => fun _ => ⟨fun _ h => (by cases h), rfl⟩
  | [x] => fun h => ⟨h, rfl⟩
  | x :: y :: rest => fun h => by
      dsimp only [f4_pair_merge] at h ⊢
      have hhead : (if x.1 && y.1 then (true, x.2.1 + y.2.1, x.2.2 + y.2.2) else (false, 0, 0)).1 = true :=
        h _ List.mem_cons_self
      have hxy : x.1 = true ∧ y.1 = true := by
        cases hx : x.1 <;> cases hy : y.1 <;> simp [hx, hy] at hhead ⊢
      have ⟨hrest_ok, hrest_sum⟩ := f4_pair_merge_spec X rest (fun q hq => h q (List.mem_cons_of_mem _ hq))
      refine ⟨?_, ?_⟩
      · intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact hxy.1
        · exact hxy.2
        · exact hrest_ok p hp
      · simp only [List.map_cons, List.sum_cons, hxy.1, hxy.2, Bool.and_self, ↓reduceIte, hrest_sum]; ring

def f4_jac_decomp_list (rk : ℕ) (tu tv : Fin 48) (c1 : ℤ) (r1 : Fin 52) (c2 : ℤ) (r2 : Fin 52)
    (i j l : Fin 52) (ms : List (Fin 52)) : Bool × ℤ × ℤ :=
  let L0 := ms.map (f4_term_decomp rk tu tv c1 r1 c2 r2 i j l)
  let L1 := f4_pair_merge L0
  let L2 := f4_pair_merge L1
  let L3 := f4_pair_merge L2
  let L4 := f4_pair_merge L3
  let L5 := f4_pair_merge L4
  match f4_pair_merge L5 with
  | [res] => res
  | _ => (false, 0, 0)

theorem f4_jac_decomp_list_spec (Nfn : Fin 48 → Fin 48 → ℤ)
    (hanti : ∀ a b, f4_sum_idx a b > 0 → Nfn a b = -Nfn b a)
    (rk : ℕ) (hknown : ∀ a b, 0 < f4_pair_rank a b → f4_pair_rank a b < rk → Nfn a b = f4_N0 a b)
    (tu tv : Fin 48) (htvtu : f4_sum_idx tv tu > 0)
    (c1 : ℤ) (r1 : Fin 52) (c2 : ℤ) (r2 : Fin 52) (i j l : Fin 52) (ms : List (Fin 52)) :
    let res := f4_jac_decomp_list rk tu tv c1 r1 c2 r2 i j l ms
    res.1 = true →
      (ms.map (fun m =>
        c1 * (f4_mk_br Nfn i j m * f4_mk_br Nfn m l r1 +
              f4_mk_br Nfn j l m * f4_mk_br Nfn m i r1 +
              f4_mk_br Nfn l i m * f4_mk_br Nfn m j r1) +
        c2 * (f4_mk_br Nfn i j m * f4_mk_br Nfn m l r2 +
              f4_mk_br Nfn j l m * f4_mk_br Nfn m i r2 +
              f4_mk_br Nfn l i m * f4_mk_br Nfn m j r2))).sum =
      res.2.1 * Nfn tu tv + res.2.2 := by
  dsimp only [f4_jac_decomp_list]
  set L0 := ms.map (f4_term_decomp rk tu tv c1 r1 c2 r2 i j l)
  set L5 := f4_pair_merge (f4_pair_merge (f4_pair_merge (f4_pair_merge (f4_pair_merge L0))))
  cases h6 : f4_pair_merge L5 with
  | nil => intro h; cases h
  | cons res rest =>
    cases rest with
    | cons _ _ => intro h; cases h
    | nil =>
      intro hres
      have hok6 : ∀ q ∈ f4_pair_merge L5, q.1 = true := by
        rw [h6]; intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hres
      have ⟨hok5, hs5⟩ := f4_pair_merge_spec (Nfn tu tv) L5 hok6
      have ⟨hok4, hs4⟩ := f4_pair_merge_spec (Nfn tu tv) _ hok5
      have ⟨hok3, hs3⟩ := f4_pair_merge_spec (Nfn tu tv) _ hok4
      have ⟨hok2, hs2⟩ := f4_pair_merge_spec (Nfn tu tv) _ hok3
      have ⟨hok1, hs1⟩ := f4_pair_merge_spec (Nfn tu tv) _ hok2
      have ⟨hok0, hs0⟩ := f4_pair_merge_spec (Nfn tu tv) L0 hok1
      have hmap_eq : ms.map (fun m =>
          c1 * (f4_mk_br Nfn i j m * f4_mk_br Nfn m l r1 +
                f4_mk_br Nfn j l m * f4_mk_br Nfn m i r1 +
                f4_mk_br Nfn l i m * f4_mk_br Nfn m j r1) +
          c2 * (f4_mk_br Nfn i j m * f4_mk_br Nfn m l r2 +
                f4_mk_br Nfn j l m * f4_mk_br Nfn m i r2 +
                f4_mk_br Nfn l i m * f4_mk_br Nfn m j r2)) =
          L0.map (fun p => p.2.1 * Nfn tu tv + p.2.2) := by
        dsimp only [L0]; rw [List.map_map]
        apply List.map_congr_left; intro m hm
        have htm : (f4_term_decomp rk tu tv c1 r1 c2 r2 i j l m).1 = true :=
          hok0 _ (List.mem_map_of_mem hm)
        dsimp only [Function.comp, f4_term_decomp] at htm ⊢
        split_ifs at htm with hp
        rw [if_pos hp]
        simp only [Bool.and_eq_true] at hp
        rcases hp with ⟨⟨h1, h2⟩, h3⟩
        have e1 := f4_prod_decomp_spec Nfn hanti rk hknown tu tv htvtu c1 r1 c2 r2 i j m l h1
        have e2 := f4_prod_decomp_spec Nfn hanti rk hknown tu tv htvtu c1 r1 c2 r2 j l m i h2
        have e3 := f4_prod_decomp_spec Nfn hanti rk hknown tu tv htvtu c1 r1 c2 r2 l i m j h3
        dsimp only; linarith
      rw [hmap_eq, hs0, hs1, hs2, hs3, hs4, hs5, h6, List.map_singleton, List.sum_singleton]

def f4_step_ok (s : Fin 388) : Bool :=
  match f4_sched s with
  | (i, j, l, r1, c1, r2, c2, tu, tv) =>
    let rk := s.val + 2
    let d := f4_jac_decomp_list rk tu tv c1 r1 c2 r2 i j l (List.finRange 52)
    decide (f4_sum_idx tu tv > 0) && decide (f4_sum_idx tv tu > 0) &&
    decide (f4_pair_rank tu tv = rk) && decide (f4_pair_rank tv tu = rk) &&
    decide (f4_N0 tv tu = -f4_N0 tu tv) &&
    d.1 && decide (d.2.1 ≠ 0) && decide (d.2.1 * f4_N0 tu tv + d.2.2 = 0)

def f4_ok_chunk ( base : ℕ ) : Bool :=
  (List.finRange 97).all (fun r =>
    if h : base + r.val < 388 then f4_step_ok ⟨base + r.val, h⟩ else true)

theorem f4_ok_c0 : f4_ok_chunk 0 = true := by decide
theorem f4_ok_c1 : f4_ok_chunk 97 = true := by decide
theorem f4_ok_c2 : f4_ok_chunk 194 = true := by decide
theorem f4_ok_c3 : f4_ok_chunk 291 = true := by decide

theorem f4_step_ok_true (s : Fin 388) : f4_step_ok s = true := by
  have hchunk : ∀ base : ℕ, f4_ok_chunk base = true → base ≤ s.val → s.val < base + 97 →
      f4_step_ok s = true := by
    intro base hc hlo hhi
    dsimp only [f4_ok_chunk] at hc
    rw [List.all_eq_true] at hc
    let r : Fin 97 := ⟨s.val - base, by omega⟩
    have hr := hc r (List.mem_finRange r)
    have hlt : base + r.val < 388 := by dsimp [r]; omega
    rw [dif_pos hlt] at hr
    have hfin : (⟨base + r.val, hlt⟩ : Fin 388) = s := by ext; dsimp [r]; omega
    rwa [hfin] at hr
  by_cases h1 : s.val < 97
  · exact hchunk 0 f4_ok_c0 (by omega) (by omega)
  · by_cases h2 : s.val < 194
    · exact hchunk 97 f4_ok_c1 (by omega) (by omega)
    · by_cases h3 : s.val < 291
      · exact hchunk 194 f4_ok_c2 (by omega) (by omega)
      · exact hchunk 291 f4_ok_c3 (by omega) (by omega)

def f4_rank_pair_match : Bool :=
  (List.finRange 48).all (fun x =>
    (List.finRange 48).all (fun y =>
      let rk := f4_pair_rank x y
      if h : 2 ≤ rk ∧ rk < 390 then
        let s : Fin 388 := ⟨rk - 2, by omega⟩
        match f4_sched s with
        | (_, _, _, _, _, _, _, tu, tv) =>
          decide ((x = tu ∧ y = tv) ∨ (x = tv ∧ y = tu))
      else true))

theorem f4_rank_pair_match_true : f4_rank_pair_match = true := by decide

theorem f4_N_unique_by_rank (Nfn : Fin 48 → Fin 48 → ℤ)
    (hanti : ∀ a b, f4_sum_idx a b > 0 → Nfn a b = -Nfn b a)
    (hextra : ∀ a b, f4_pair_rank a b = 1 → Nfn a b = f4_N0 a b)
    (hjac : ∀ i j l r : Fin 52, ∑ m : Fin 52,
      (f4_mk_br Nfn i j m * f4_mk_br Nfn m l r +
       f4_mk_br Nfn j l m * f4_mk_br Nfn m i r +
       f4_mk_br Nfn l i m * f4_mk_br Nfn m j r) = 0) :
    ∀ rk : ℕ, rk ≤ 390 → ∀ a b : Fin 48, 0 < f4_pair_rank a b → f4_pair_rank a b < rk →
      Nfn a b = f4_N0 a b := by
  intro rk
  induction rk with
  | zero => intro _ a b hpos hlt; omega
  | succ rk ih =>
      intro hrk a b hpos hlt
      by_cases hprev : f4_pair_rank a b < rk
      · exact ih (by omega) a b hpos hprev
      · have heq : f4_pair_rank a b = rk := by omega
        by_cases hrk1 : rk = 1
        · exact hextra a b (heq.trans hrk1)
        · have hs_lt : rk - 2 < 388 := by omega
          let s : Fin 388 := ⟨rk - 2, hs_lt⟩
          have hs_rk : s.val + 2 = rk := by dsimp [s]; omega
          have hok := f4_step_ok_true s
          dsimp only [f4_step_ok] at hok
          rcases hsched : f4_sched s with ⟨i, j, l, r1, c1, r2, c2, tu, tv⟩
          rw [hsched] at hok
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨⟨⟨⟨⟨⟨⟨htutv, htvtu⟩, hrk_tu⟩, hrk_tv⟩, hN0_anti⟩, hd⟩, hcoeff⟩, hsol⟩
          rw [hs_rk] at hrk_tu hrk_tv hd hcoeff hsol
          have hknown := ih (by omega)
          have hsum_eq : ((List.finRange 52).map (fun m =>
              c1 * (f4_mk_br Nfn i j m * f4_mk_br Nfn m l r1 +
                    f4_mk_br Nfn j l m * f4_mk_br Nfn m i r1 +
                    f4_mk_br Nfn l i m * f4_mk_br Nfn m j r1) +
              c2 * (f4_mk_br Nfn i j m * f4_mk_br Nfn m l r2 +
                    f4_mk_br Nfn j l m * f4_mk_br Nfn m i r2 +
                    f4_mk_br Nfn l i m * f4_mk_br Nfn m j r2))).sum = 0 := by
            rw [← Fin.sum_univ_def, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                hjac i j l r1, hjac i j l r2]; ring
          have eq12 := f4_jac_decomp_list_spec Nfn hanti rk hknown tu tv htvtu c1 r1 c2 r2 i j l (List.finRange 52) hd
          rw [hsum_eq] at eq12
          have hcomb : (f4_jac_decomp_list rk tu tv c1 r1 c2 r2 i j l (List.finRange 52)).2.1 *
              (Nfn tu tv - f4_N0 tu tv) = 0 := by linarith
          have htu_eq : Nfn tu tv = f4_N0 tu tv :=
            sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hcoeff)
          have hm := f4_rank_pair_match_true
          dsimp only [f4_rank_pair_match] at hm
          rw [List.all_eq_true] at hm
          have hmx := hm a (List.mem_finRange a); rw [List.all_eq_true] at hmx
          have hmy := hmx b (List.mem_finRange b)
          have hcond : 2 ≤ f4_pair_rank a b ∧ f4_pair_rank a b < 390 := by omega
          rw [dif_pos hcond] at hmy
          have hs_eq : (⟨f4_pair_rank a b - 2, by omega⟩ : Fin 388) = s := by
            ext; dsimp [s]; omega
          rw [hs_eq, hsched, decide_eq_true_eq] at hmy
          rcases hmy with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
          · rw [ha1, hb1, htu_eq]
          · have ha_anti := hanti tv tu htvtu
            rw [ha1, hb1, ha_anti, htu_eq, hN0_anti]

theorem f4_mk_br_eq_br52 (Nfn : Fin 48 → Fin 48 → ℤ)
    (hanti : ∀ a b, f4_sum_idx a b > 0 → Nfn a b = -Nfn b a)
    (hextra : ∀ a b, f4_pair_rank a b = 1 → Nfn a b = f4_N0 a b)
    (hjac : ∀ i j l r : Fin 52, ∑ m : Fin 52,
      (f4_mk_br Nfn i j m * f4_mk_br Nfn m l r +
       f4_mk_br Nfn j l m * f4_mk_br Nfn m i r +
       f4_mk_br Nfn l i m * f4_mk_br Nfn m j r) = 0)
    (i j l : Fin 52) : f4_mk_br Nfn i j l = f4_br52 i j l := by
  have hall := f4_N_unique_by_rank Nfn hanti hextra hjac 390 (by omega)
  have hrk_bdd : ∀ a b : Fin 48, f4_sum_idx a b > 0 →
      0 < f4_pair_rank a b ∧ f4_pair_rank a b < 390 := by
    have hc : ((List.finRange 48).all (fun a =>
      (List.finRange 48).all (fun b =>
        if f4_sum_idx a b > 0 then decide (0 < f4_pair_rank a b ∧ f4_pair_rank a b < 390)
        else true))) = true := by decide
    intro a b hs
    rw [List.all_eq_true] at hc
    have ha := hc a (List.mem_finRange a); rw [List.all_eq_true] at ha
    have hb := ha b (List.mem_finRange b)
    rwa [ite_eq_left_iff.mpr (fun h => (h hs).elim), decide_eq_true_eq] at hb
  dsimp only [f4_br52, f4_mk_br]
  split_ifs with h1 h2
  · have hbnd := hrk_bdd ⟨i.val - 4, by omega⟩ ⟨j.val - 4, by omega⟩ h2.2.1
    exact hall _ _ hbnd.1 hbnd.2
  · rfl
  · rfl

theorem f4_choose_sign (n eu ev n0 : ℤ)
    (hu : eu = 1 ∨ eu = -1) (hv : ev = 1 ∨ ev = -1)
    (habs : n.natAbs = n0.natAbs) (hn0 : n0 = 1 ∨ n0 = -1 ∨ n0 = 2 ∨ n0 = -2) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ eu * ev * e * n = n0 := by
  rcases Int.natAbs_eq n with hn | hn
  · rw [habs] at hn
    rcases hn0 with rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    all_goals first | exact ⟨1, Or.inl rfl, by omega⟩ | exact ⟨-1, Or.inr rfl, by omega⟩
  · rw [habs] at hn
    rcases hn0 with rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    all_goals first | exact ⟨1, Or.inl rfl, by omega⟩ | exact ⟨-1, Or.inr rfl, by omega⟩

theorem f4_rk1_sum_bdd : ∀ a b : Fin 48, f4_pair_rank a b = 1 →
    0 < f4_sum_idx a b ∧ f4_sum_idx a b ≤ 24 := by
  have hc : ((List.finRange 48).all (fun a =>
    (List.finRange 48).all (fun b =>
      if f4_pair_rank a b = 1 then decide (0 < f4_sum_idx a b ∧ f4_sum_idx a b ≤ 24)
      else true))) = true := by decide
  intro a b hr
  rw [List.all_eq_true] at hc
  have ha := hc a (List.mem_finRange a); rw [List.all_eq_true] at ha
  have hb := ha b (List.mem_finRange b)
  rwa [ite_eq_left_iff.mpr (fun h => (h hr).elim), decide_eq_true_eq] at hb

theorem f4_hex_cases : ∀ (a b : Fin 48) (hr : f4_pair_rank a b = 1),
    let ua : Fin 24 := ⟨a.val % 24, Nat.mod_lt _ (by decide)⟩
    let ub : Fin 24 := ⟨b.val % 24, Nat.mod_lt _ (by decide)⟩
    let w : Fin 24 := ⟨f4_sum_idx a b - 1, by have hb := f4_rk1_sum_bdd a b hr; omega⟩
    a.val < 24 ∧ b.val < 24 ∧
    (((ua, ub, w, f4_N0 a b) ∈ ([(0,1,4,1),(1,2,5,1),(2,3,6,1),(0,5,7,1),(1,5,8,2),(1,6,9,1),(0,8,10,1),(0,9,11,1),(1,9,12,2),(0,10,13,2),(0,12,14,1),(2,12,15,1),(0,14,16,2),(0,15,17,1),(0,17,18,2),(1,17,19,1),(0,19,20,1),(1,20,21,2),(2,21,22,1),(3,22,23,1)] : List (Fin 24 × Fin 24 × Fin 24 × ℤ))) ∨
     ((ub, ua, w, -f4_N0 a b) ∈ ([(0,1,4,1),(1,2,5,1),(2,3,6,1),(0,5,7,1),(1,5,8,2),(1,6,9,1),(0,8,10,1),(0,9,11,1),(1,9,12,2),(0,10,13,2),(0,12,14,1),(2,12,15,1),(0,14,16,2),(0,15,17,1),(0,17,18,2),(1,17,19,1),(0,19,20,1),(1,20,21,2),(2,21,22,1),(3,22,23,1)] : List (Fin 24 × Fin 24 × Fin 24 × ℤ)))) := by
  have hc : ((List.finRange 48).all (fun a =>
    (List.finRange 48).all (fun b =>
      if hr : f4_pair_rank a b = 1 then
        let ua : Fin 24 := ⟨a.val % 24, Nat.mod_lt _ (by decide)⟩
        let ub : Fin 24 := ⟨b.val % 24, Nat.mod_lt _ (by decide)⟩
        let w : Fin 24 := ⟨f4_sum_idx a b - 1, by have hb := f4_rk1_sum_bdd a b hr; omega⟩
        decide (a.val < 24 ∧ b.val < 24 ∧
          (((ua, ub, w, f4_N0 a b) ∈ ([(0,1,4,1),(1,2,5,1),(2,3,6,1),(0,5,7,1),(1,5,8,2),(1,6,9,1),(0,8,10,1),(0,9,11,1),(1,9,12,2),(0,10,13,2),(0,12,14,1),(2,12,15,1),(0,14,16,2),(0,15,17,1),(0,17,18,2),(1,17,19,1),(0,19,20,1),(1,20,21,2),(2,21,22,1),(3,22,23,1)] : List (Fin 24 × Fin 24 × Fin 24 × ℤ))) ∨
           ((ub, ua, w, -f4_N0 a b) ∈ ([(0,1,4,1),(1,2,5,1),(2,3,6,1),(0,5,7,1),(1,5,8,2),(1,6,9,1),(0,8,10,1),(0,9,11,1),(1,9,12,2),(0,10,13,2),(0,12,14,1),(2,12,15,1),(0,14,16,2),(0,15,17,1),(0,17,18,2),(1,17,19,1),(0,19,20,1),(1,20,21,2),(2,21,22,1),(3,22,23,1)] : List (Fin 24 × Fin 24 × Fin 24 × ℤ)))))
      else true))) = true := by decide
  intro a b hr
  rw [List.all_eq_true] at hc
  have ha := hc a (List.mem_finRange a); rw [List.all_eq_true] at ha
  have hb := ha b (List.mem_finRange b)
  rwa [dif_pos hr, decide_eq_true_eq] at hb

theorem f4_eps_exists (N : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℤ)
    (hN_anti : ∀ u v : Fin 24, f4_sum_idx ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ > 0 →
      N (f4_pos u) (f4_pos v) = -N (f4_pos v) (f4_pos u))
    (hN_abs : ∀ u v : Fin 24, f4_pair_rank ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = 1 →
      (N (f4_pos u) (f4_pos v)).natAbs = (f4_N0 ⟨u.val, by omega⟩ ⟨v.val, by omega⟩).natAbs) :
    ∃ eps : Fin 24 → ℤ,
      (∀ i : Fin 24, eps i = 1 ∨ eps i = -1) ∧
      (∀ i : Fin 24, i.val < 4 → eps i = 1) ∧
      (∀ a b : Fin 48, ∀ hr : f4_pair_rank a b = 1,
        let w : Fin 24 := ⟨f4_sum_idx a b - 1, by
          have hb := f4_rk1_sum_bdd a b hr; omega⟩
        let ua : Fin 24 := ⟨a.val % 24, Nat.mod_lt _ (by decide)⟩
        let ub : Fin 24 := ⟨b.val % 24, Nat.mod_lt _ (by decide)⟩
        eps ua * eps ub * eps w * N (f4_pos ua) (f4_pos ub) = f4_N0 a b) := by
  let e0 : ℤ := 1; have hpm0 : e0 = 1 ∨ e0 = -1 := Or.inl rfl
  let e1 : ℤ := 1; have hpm1 : e1 = 1 ∨ e1 = -1 := Or.inl rfl
  let e2 : ℤ := 1; have hpm2 : e2 = 1 ∨ e2 = -1 := Or.inl rfl
  let e3 : ℤ := 1; have hpm3 : e3 = 1 ∨ e3 = -1 := Or.inl rfl
  obtain ⟨e4, hpm4, hex4⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e0 * e1 * e * N (f4_pos 0) (f4_pos 1) = 1 := f4_choose_sign (N (f4_pos 0) (f4_pos 1)) e0 e1 (1) hpm0 hpm1 (hN_abs 0 1 (by decide)) (by decide)
  obtain ⟨e5, hpm5, hex5⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e1 * e2 * e * N (f4_pos 1) (f4_pos 2) = 1 := f4_choose_sign (N (f4_pos 1) (f4_pos 2)) e1 e2 (1) hpm1 hpm2 (hN_abs 1 2 (by decide)) (by decide)
  obtain ⟨e6, hpm6, hex6⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e2 * e3 * e * N (f4_pos 2) (f4_pos 3) = 1 := f4_choose_sign (N (f4_pos 2) (f4_pos 3)) e2 e3 (1) hpm2 hpm3 (hN_abs 2 3 (by decide)) (by decide)
  obtain ⟨e7, hpm7, hex7⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e0 * e5 * e * N (f4_pos 0) (f4_pos 5) = 1 := f4_choose_sign (N (f4_pos 0) (f4_pos 5)) e0 e5 (1) hpm0 hpm5 (hN_abs 0 5 (by decide)) (by decide)
  obtain ⟨e8, hpm8, hex8⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e1 * e5 * e * N (f4_pos 1) (f4_pos 5) = 2 := f4_choose_sign (N (f4_pos 1) (f4_pos 5)) e1 e5 (2) hpm1 hpm5 (hN_abs 1 5 (by decide)) (by decide)
  obtain ⟨e9, hpm9, hex9⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e1 * e6 * e * N (f4_pos 1) (f4_pos 6) = 1 := f4_choose_sign (N (f4_pos 1) (f4_pos 6)) e1 e6 (1) hpm1 hpm6 (hN_abs 1 6 (by decide)) (by decide)
  obtain ⟨e10, hpm10, hex10⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e0 * e8 * e * N (f4_pos 0) (f4_pos 8) = 1 := f4_choose_sign (N (f4_pos 0) (f4_pos 8)) e0 e8 (1) hpm0 hpm8 (hN_abs 0 8 (by decide)) (by decide)
  obtain ⟨e11, hpm11, hex11⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e0 * e9 * e * N (f4_pos 0) (f4_pos 9) = 1 := f4_choose_sign (N (f4_pos 0) (f4_pos 9)) e0 e9 (1) hpm0 hpm9 (hN_abs 0 9 (by decide)) (by decide)
  obtain ⟨e12, hpm12, hex12⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e1 * e9 * e * N (f4_pos 1) (f4_pos 9) = 2 := f4_choose_sign (N (f4_pos 1) (f4_pos 9)) e1 e9 (2) hpm1 hpm9 (hN_abs 1 9 (by decide)) (by decide)
  obtain ⟨e13, hpm13, hex13⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e0 * e10 * e * N (f4_pos 0) (f4_pos 10) = 2 := f4_choose_sign (N (f4_pos 0) (f4_pos 10)) e0 e10 (2) hpm0 hpm10 (hN_abs 0 10 (by decide)) (by decide)
  obtain ⟨e14, hpm14, hex14⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e0 * e12 * e * N (f4_pos 0) (f4_pos 12) = 1 := f4_choose_sign (N (f4_pos 0) (f4_pos 12)) e0 e12 (1) hpm0 hpm12 (hN_abs 0 12 (by decide)) (by decide)
  obtain ⟨e15, hpm15, hex15⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e2 * e12 * e * N (f4_pos 2) (f4_pos 12) = 1 := f4_choose_sign (N (f4_pos 2) (f4_pos 12)) e2 e12 (1) hpm2 hpm12 (hN_abs 2 12 (by decide)) (by decide)
  obtain ⟨e16, hpm16, hex16⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e0 * e14 * e * N (f4_pos 0) (f4_pos 14) = 2 := f4_choose_sign (N (f4_pos 0) (f4_pos 14)) e0 e14 (2) hpm0 hpm14 (hN_abs 0 14 (by decide)) (by decide)
  obtain ⟨e17, hpm17, hex17⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e0 * e15 * e * N (f4_pos 0) (f4_pos 15) = 1 := f4_choose_sign (N (f4_pos 0) (f4_pos 15)) e0 e15 (1) hpm0 hpm15 (hN_abs 0 15 (by decide)) (by decide)
  obtain ⟨e18, hpm18, hex18⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e0 * e17 * e * N (f4_pos 0) (f4_pos 17) = 2 := f4_choose_sign (N (f4_pos 0) (f4_pos 17)) e0 e17 (2) hpm0 hpm17 (hN_abs 0 17 (by decide)) (by decide)
  obtain ⟨e19, hpm19, hex19⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e1 * e17 * e * N (f4_pos 1) (f4_pos 17) = 1 := f4_choose_sign (N (f4_pos 1) (f4_pos 17)) e1 e17 (1) hpm1 hpm17 (hN_abs 1 17 (by decide)) (by decide)
  obtain ⟨e20, hpm20, hex20⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e0 * e19 * e * N (f4_pos 0) (f4_pos 19) = 1 := f4_choose_sign (N (f4_pos 0) (f4_pos 19)) e0 e19 (1) hpm0 hpm19 (hN_abs 0 19 (by decide)) (by decide)
  obtain ⟨e21, hpm21, hex21⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e1 * e20 * e * N (f4_pos 1) (f4_pos 20) = 2 := f4_choose_sign (N (f4_pos 1) (f4_pos 20)) e1 e20 (2) hpm1 hpm20 (hN_abs 1 20 (by decide)) (by decide)
  obtain ⟨e22, hpm22, hex22⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e2 * e21 * e * N (f4_pos 2) (f4_pos 21) = 1 := f4_choose_sign (N (f4_pos 2) (f4_pos 21)) e2 e21 (1) hpm2 hpm21 (hN_abs 2 21 (by decide)) (by decide)
  obtain ⟨e23, hpm23, hex23⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ e3 * e22 * e * N (f4_pos 3) (f4_pos 22) = 1 := f4_choose_sign (N (f4_pos 3) (f4_pos 22)) e3 e22 (1) hpm3 hpm22 (hN_abs 3 22 (by decide)) (by decide)
  let eps : Fin 24 → ℤ := fun i => (ite (i.val<12)
  (ite (i.val<6) (ite (i.val<3) (ite (i.val<1) e0 (ite (i.val<2) e1 e2)) (ite (i.val<4) e3 (ite (i.val<5) e4 e5))) (ite (i.val<9) (ite (i.val<7) e6 (ite (i.val<8) e7 e8)) (ite (i.val<10) e9 (ite (i.val<11) e10 e11))))
  (ite (i.val<18) (ite (i.val<15) (ite (i.val<13) e12 (ite (i.val<14) e13 e14)) (ite (i.val<16) e15 (ite (i.val<17) e16 e17))) (ite (i.val<21) (ite (i.val<19) e18 (ite (i.val<20) e19 e20)) (ite (i.val<22) e21 (ite (i.val<23) e22 e23)))))
  refine ⟨eps, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hpm0
    · exact hpm1
    · exact hpm2
    · exact hpm3
    · exact hpm4
    · exact hpm5
    · exact hpm6
    · exact hpm7
    · exact hpm8
    · exact hpm9
    · exact hpm10
    · exact hpm11
    · exact hpm12
    · exact hpm13
    · exact hpm14
    · exact hpm15
    · exact hpm16
    · exact hpm17
    · exact hpm18
    · exact hpm19
    · exact hpm20
    · exact hpm21
    · exact hpm22
    · exact hpm23
  · intro i hi; fin_cases i <;> dsimp at hi ⊢ <;> first | rfl | omega
  · have hpos_ex : ∀ (u v w : Fin 24) (n0 : ℤ),
        (u, v, w, n0) ∈ ([(0,1,4,1),(1,2,5,1),(2,3,6,1),(0,5,7,1),(1,5,8,2),(1,6,9,1),(0,8,10,1),(0,9,11,1),(1,9,12,2),(0,10,13,2),(0,12,14,1),(2,12,15,1),(0,14,16,2),(0,15,17,1),(0,17,18,2),(1,17,19,1),(0,19,20,1),(1,20,21,2),(2,21,22,1),(3,22,23,1)] : List (Fin 24 × Fin 24 × Fin 24 × ℤ)) →
        eps u * eps v * eps w * N (f4_pos u) (f4_pos v) = n0 := by
      intro u v w n0 hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem | hmem
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex4
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex5
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex6
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex7
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex8
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex9
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex10
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex11
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex12
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex13
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex14
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex15
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex16
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex17
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex18
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex19
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex20
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex21
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex22
      · rcases hmem with ⟨rfl, rfl, rfl, rfl⟩; exact hex23
    intro a b hr
    rcases f4_hex_cases a b hr with ⟨ha24, hb24, hmem | hmem⟩
    · exact hpos_ex _ _ _ _ hmem
    · have hp := hpos_ex _ _ _ _ hmem
      dsimp only at hp ⊢
      have hsum_pos : f4_sum_idx ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ > 0 := (f4_rk1_sum_bdd a b hr).1
      have hua : (⟨a.val % 24, Nat.mod_lt _ (by decide)⟩ : Fin 24) = ⟨a.val, ha24⟩ := Fin.ext (Nat.mod_eq_of_lt ha24)
      have hub : (⟨b.val % 24, Nat.mod_lt _ (by decide)⟩ : Fin 24) = ⟨b.val, hb24⟩ := Fin.ext (Nat.mod_eq_of_lt hb24)
      have hanti_ab := hN_anti ⟨a.val, ha24⟩ ⟨b.val, hb24⟩ hsum_pos
      rw [← hua, ← hub] at hanti_ab
      rw [hanti_ab]
      linarith


 

def f4_to52 (σ : Equiv.Perm (Fin 24)) : (Fin 4 ⊕ (Bool × Fin 24)) ≃ Fin 52 where
  toFun
    | Sum.inl q => ⟨q.val, by omega⟩
    | Sum.inr (true, i) => ⟨4 + (σ i).val, by omega⟩
    | Sum.inr (false, i) => ⟨28 + (σ i).val, by omega⟩
  invFun m :=
    if h1 : m.val < 4 then Sum.inl ⟨m.val, h1⟩
    else if h2 : m.val < 28 then Sum.inr (true, σ.symm ⟨m.val - 4, by omega⟩)
    else Sum.inr (false, σ.symm ⟨m.val - 28, by omega⟩)
  left_inv x := by
    rcases x with q | ⟨b, i⟩
    · dsimp; rw [dif_pos q.isLt]
    · cases b <;> dsimp
      · have h1 : ¬ (28 + (σ i).val < 4) := by omega
        have h2 : ¬ (28 + (σ i).val < 28) := by omega
        rw [dif_neg h1, dif_neg h2]; simp
      · have h1 : ¬ (4 + (σ i).val < 4) := by omega
        have h2 : 4 + (σ i).val < 28 := by omega
        rw [dif_neg h1, dif_pos h2]; simp
  right_inv m := by
    dsimp
    split_ifs with h1 h2
    · ext; rfl
    · ext; dsimp; rw [Equiv.apply_symm_apply]; dsimp; omega
    · ext; dsimp; rw [Equiv.apply_symm_apply]; dsimp; omega

def f4_sgn48 (eps : Fin 24 → ℤ) (c : Fin 48) : ℤ :=
  eps ⟨c.val % 24, Nat.mod_lt _ (by decide)⟩

def f4_sgn52 (eps : Fin 24 → ℤ) (m : Fin 52) : ℤ :=
  if h : m.val < 4 then 1 else f4_sgn48 eps ⟨m.val - 4, by omega⟩

def f4_sgnJ (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ) :
    (Fin 4 ⊕ (Bool × Fin 24)) → ℤ
  | Sum.inl _ => 1
  | Sum.inr (_, i) => eps (σ i)

theorem f4_sgnJ_eq_sgn52 (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (x : Fin 4 ⊕ (Bool × Fin 24)) :
    f4_sgnJ σ eps x = f4_sgn52 eps (f4_to52 σ x) := by
  rcases x with q | ⟨b, i⟩
  · dsimp [f4_sgnJ, f4_sgn52, f4_to52]; rw [dif_pos q.isLt]
  · cases b <;> dsimp [f4_sgnJ, f4_sgn52, f4_sgn48, f4_to52]
    · have h1 : ¬ (28 + (σ i).val < 4) := by omega
      rw [dif_neg h1]
      congr 1; ext; dsimp; omega
    · have h1 : ¬ (4 + (σ i).val < 4) := by omega
      rw [dif_neg h1]
      congr 1; ext; dsimp; omega

theorem f4_sgn52_sq (eps : Fin 24 → ℤ) (heps : ∀ i, eps i = 1 ∨ eps i = -1)
    (m : Fin 52) : f4_sgn52 eps m * f4_sgn52 eps m = 1 := by
  dsimp [f4_sgn52, f4_sgn48]
  split_ifs with h
  · rfl
  · rcases heps ⟨(m.val - 4) % 24, Nat.mod_lt _ (by decide)⟩ with h1 | h1 <;> rw [h1] <;> rfl

theorem f4_sgnJ_sq (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ)
    (heps : ∀ i, eps i = 1 ∨ eps i = -1) (x : Fin 4 ⊕ (Bool × Fin 24)) :
    f4_sgnJ σ eps x * f4_sgnJ σ eps x = 1 := by
  rw [f4_sgnJ_eq_sgn52, f4_sgn52_sq eps heps]

theorem f4_rt52_to52 (a : Fin 24 → Fin 4 → ℤ) (σ : Equiv.Perm (Fin 24))
    (hσ : ∀ i, a i = f4_pos (σ i)) (x : Fin 4 ⊕ (Bool × Fin 24)) :
    Sum.elim (fun _ => (0 : Fin 4 → ℤ)) (fun t : Bool × Fin 24 => if t.1 then a t.2 else -(a t.2)) x =
      f4_rt52 (f4_to52 σ x) := by
  rcases x with q | ⟨b, i⟩
  · dsimp [f4_rt52, f4_to52]; rw [dif_pos q.isLt]
  · cases b <;> dsimp [f4_rt52, f4_rt48, f4_to52]
    · have h1 : ¬ (28 + (σ i).val < 4) := by omega
      have h2 : ¬ (28 + (σ i).val - 4 < 24) := by omega
      rw [dif_neg h1, dif_neg h2, hσ i]
      congr 2; ext; dsimp; omega
    · have h1 : ¬ (4 + (σ i).val < 4) := by omega
      have h2 : 4 + (σ i).val - 4 < 24 := by omega
      rw [dif_neg h1, dif_pos h2, hσ i]
      congr 1; ext; dsimp; omega

def f4_veq (u v : Fin 4 → ℤ) : Bool :=
  decide (u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3)

theorem f4_veq_iff (u v : Fin 4 → ℤ) : f4_veq u v = true ↔ u = v := by
  dsimp [f4_veq]; rw [decide_eq_true_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩; ext i; fin_cases i <;> assumption
  · intro h; subst h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem f4_is_pos_or_neg_iff (v : Fin 4 → ℤ) :
    (f4_is_pos_vec v || f4_is_pos_vec (-v)) = true ↔ ∃ c : Fin 48, v = f4_rt48 c := by
  have hpos : ∀ w : Fin 4 → ℤ, f4_is_pos_vec w = true ↔ ∃ u : Fin 24, w = f4_pos u := by
    intro w; rw [← f4_pos_iff, f4_B_eq_Bf_ring]; dsimp [f4_is_pos_vec]
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_congr_left_iff]
    intro _; constructor
    · rintro ⟨h0, h1, h2, h3⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  rw [Bool.or_eq_true, hpos v, hpos (-v)]
  constructor
  · rintro (⟨u, rfl⟩ | ⟨u, hneg⟩)
    · exact ⟨⟨u.val, by omega⟩, by dsimp [f4_rt48]; rw [dif_pos u.isLt]⟩
    · refine ⟨⟨u.val + 24, by omega⟩, ?_⟩
      have hnot : ¬ ((⟨u.val + 24, by omega⟩ : Fin 48).val < 24) := by dsimp; omega
      unfold f4_rt48; rw [dif_neg hnot]
      have hsub : (⟨(⟨u.val + 24, by omega⟩ : Fin 48).val - 24, by omega⟩ : Fin 24) = u := by
        ext; dsimp; omega
      rw [hsub, ← hneg, neg_neg]
  · rintro ⟨c, rfl⟩; dsimp [f4_rt48]; split_ifs with hc
    · exact Or.inl ⟨⟨c.val, hc⟩, rfl⟩
    · right; rw [neg_neg]; exact ⟨⟨c.val - 24, by omega⟩, rfl⟩

theorem f4_rt52_inj_roots : ∀ m1 m2 : Fin 52, 4 ≤ m1.val → 4 ≤ m2.val →
    f4_rt52 m1 = f4_rt52 m2 → m1 = m2 := by
  have hc : ((List.finRange 52).all (fun m1 =>
    (List.finRange 52).all (fun m2 =>
      if 4 ≤ m1.val ∧ 4 ≤ m2.val ∧ f4_veq (f4_rt52 m1) (f4_rt52 m2) then decide (m1 = m2)
      else true))) = true := by decide
  intro m1 m2 h1 h2 heq
  rw [List.all_eq_true] at hc
  have hm1 := hc m1 (List.mem_finRange m1); rw [List.all_eq_true] at hm1
  have hm2 := hm1 m2 (List.mem_finRange m2)
  have hcond : 4 ≤ m1.val ∧ 4 ≤ m2.val ∧ f4_veq (f4_rt52 m1) (f4_rt52 m2) = true :=
    ⟨h1, h2, (f4_veq_iff _ _).mpr heq⟩
  rwa [ite_eq_left_iff.mpr (fun h => (h hcond).elim), decide_eq_true_eq] at hm2

theorem f4_rt52_ne_zero : ∀ m : Fin 52, 4 ≤ m.val → f4_rt52 m ≠ 0 := by
  have hc : ((List.finRange 52).all (fun m =>
    if 4 ≤ m.val then !f4_veq (f4_rt52 m) 0 else true)) = true := by decide
  intro m hm heq
  rw [List.all_eq_true] at hc
  have h1 := hc m (List.mem_finRange m)
  rw [ite_eq_left_iff.mpr (fun h => (h hm).elim), Bool.not_eq_true'] at h1
  exact Bool.false_ne_true (h1.symm.trans ((f4_veq_iff _ _).mpr heq))

theorem f4_sum_idx_le48 (a b : Fin 48) : f4_sum_idx a b ≤ 48 := by
  dsimp [f4_sum_idx]; split_ifs <;> omega

theorem f4_sum_idx_spec : ∀ a b : Fin 48,
    (f4_sum_idx a b > 0 ↔ ∃ w : Fin 48, f4_rt48 a + f4_rt48 b = f4_rt48 w) ∧
    (∀ m : Fin 52, (f4_rt52 m = f4_rt48 a + f4_rt48 b ↔
      if b = f4_neg48 a then m.val < 4
      else f4_sum_idx a b > 0 ∧ m.val = f4_sum_idx a b + 3)) := by
  have hc_neg : ((List.finRange 48).all (fun a =>
    (List.finRange 48).all (fun b =>
      decide ((f4_veq (f4_rt48 a + f4_rt48 b) 0 = true) ↔ (b = f4_neg48 a))))) = true := by decide
  have hc_sum : ((List.finRange 48).all (fun a =>
    (List.finRange 48).all (fun b =>
      if h : f4_sum_idx a b > 0 then
        f4_veq (f4_rt52 ⟨f4_sum_idx a b + 3, by have := f4_sum_idx_le48 a b; omega⟩)
          (f4_rt48 a + f4_rt48 b)
      else true))) = true := by decide
  intro a b
  have h1 : f4_sum_idx a b > 0 ↔ ∃ w : Fin 48, f4_rt48 a + f4_rt48 b = f4_rt48 w := by
    rw [← f4_is_pos_or_neg_iff]
    dsimp [f4_sum_idx]
    cases hp1 : f4_is_pos_vec (f4_rt48 a + f4_rt48 b) <;>
      cases hp2 : f4_is_pos_vec (-(f4_rt48 a + f4_rt48 b)) <;> simp <;> omega
  refine ⟨h1, fun m => ?_⟩
  rw [List.all_eq_true] at hc_neg hc_sum
  have hna := hc_neg a (List.mem_finRange a); rw [List.all_eq_true] at hna
  have hnb := of_decide_eq_true (hna b (List.mem_finRange b))
  rw [f4_veq_iff] at hnb
  have hsa := hc_sum a (List.mem_finRange a); rw [List.all_eq_true] at hsa
  have hsb := hsa b (List.mem_finRange b)
  by_cases hneg : b = f4_neg48 a
  · rw [if_pos hneg, hnb.mpr hneg]
    by_cases hm4 : m.val < 4
    · simp only [hm4, iff_true]; dsimp [f4_rt52]; exact dif_pos hm4
    · simp only [hm4, iff_false]; exact f4_rt52_ne_zero m (by omega)
  · rw [if_neg hneg]
    have hsum_ne0 : f4_rt48 a + f4_rt48 b ≠ 0 := fun h0 => hneg (hnb.mp h0)
    constructor
    · intro hm_eq
      have hm_ge4 : 4 ≤ m.val := by
        by_contra hlt; push_neg at hlt
        have : f4_rt52 m = 0 := dif_pos hlt
        exact hsum_ne0 (hm_eq.symm.trans this)
      have hex_w : ∃ w : Fin 48, f4_rt48 a + f4_rt48 b = f4_rt48 w := by
        refine ⟨⟨m.val - 4, by omega⟩, ?_⟩
        rw [← hm_eq]; dsimp [f4_rt52]; exact dif_neg (by omega)
      have hs_pos : f4_sum_idx a b > 0 := h1.mpr hex_w
      rw [dif_pos hs_pos, f4_veq_iff] at hsb
      have hm_inj := f4_rt52_inj_roots m ⟨f4_sum_idx a b + 3, by have := f4_sum_idx_le48 a b; omega⟩
        hm_ge4 (by dsimp; omega) (hm_eq.trans hsb.symm)
      exact ⟨hs_pos, congr_arg Fin.val hm_inj⟩
    · rintro ⟨hs_pos, hm_val⟩
      rw [dif_pos hs_pos, f4_veq_iff] at hsb
      have hm_fin : m = ⟨f4_sum_idx a b + 3, by have := f4_sum_idx_le48 a b; omega⟩ := Fin.ext hm_val
      rwa [hm_fin]

theorem f4_full_gauge_bridge
    (a : Fin 24 → Fin 4 → ℤ)
    (ha_inj : Function.Injective a)
    (ha_rng : ∀ v : Fin 4 → ℤ, v ∈ Set.range a ↔
      (∀ i, 0 ≤ v i) ∧ (f4_B v v = 1 ∨ f4_B v v = 2))
    (N : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℤ)
    (hN : ∀ u v : Fin 4 → ℤ,
      (u ∈ Set.range a ∨ -u ∈ Set.range a) →
      (v ∈ Set.range a ∨ -v ∈ Set.range a) →
      (u + v ∈ Set.range a ∨ -(u + v) ∈ Set.range a) →
      N u v = -N v u ∧
      (N u v).natAbs = 1 + ((Finset.range 2).filter (fun d =>
        (v - (d + 1) • u) ∈ Set.range a ∨ -(v - (d + 1) • u) ∈ Set.range a)).card)
    (br : (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → (Fin 4 ⊕ (Bool × Fin 24)) → ℤ)
    (hbr_def : ∀ i j l : Fin 4 ⊕ (Bool × Fin 24),
      let root : (Fin 4 ⊕ (Bool × Fin 24)) → Fin 4 → ℤ := Sum.elim (fun _ => 0)
        (fun t => if t.1 then a t.2 else -(a t.2))
      let u := root i; let v := root j
      br i j l =
        match i, j with
        | Sum.inl _, Sum.inl _ => 0
        | Sum.inl q, Sum.inr _ => if l = j then (f4_B v (f4_e q) + f4_B (f4_e q) v) / f4_len q else 0
        | Sum.inr _, Sum.inl q => if l = i then -((f4_B u (f4_e q) + f4_B (f4_e q) u) / f4_len q) else 0
        | Sum.inr _, Sum.inr _ =>
            if v = -u then
              match l with
              | Sum.inl q => u q * f4_len q / f4_B u u
              | Sum.inr _ => 0
            else if root l = u + v then N u v else 0)
    (hJac : ∀ i j l r : Fin 4 ⊕ (Bool × Fin 24), ∑ b : Fin 4 ⊕ (Bool × Fin 24),
      (br i j b * br b l r + br j l b * br b i r + br l i b * br b j r) = 0) :
    ∃ (σ : Equiv.Perm (Fin 24)) (eps : Fin 24 → ℤ),
      (∀ i, a i = f4_pos (σ i)) ∧
      (∀ i, eps i = 1 ∨ eps i = -1) ∧
      (∀ i, i.val < 4 → eps i = 1) ∧
      (∀ x y l : Fin 4 ⊕ (Bool × Fin 24),
        br x y l = f4_sgnJ σ eps x * f4_sgnJ σ eps y * f4_sgnJ σ eps l *
          f4_br52 (f4_to52 σ x) (f4_to52 σ y) (f4_to52 σ l)) := by
  let σ := f4_perm_of_a a ha_inj ha_rng
  have hσ : ∀ i, a i = f4_pos (σ i) := f4_perm_of_a_spec a ha_inj ha_rng
  have hpos_in_rng : ∀ u : Fin 24, f4_pos u ∈ Set.range a := fun u =>
    ⟨σ.symm u, by rw [hσ, Equiv.apply_symm_apply]⟩
  have hisRoot_iff : ∀ v : Fin 4 → ℤ,
      (v ∈ Set.range a ∨ -v ∈ Set.range a) ↔ ∃ c : Fin 48, v = f4_rt48 c := by
    intro v
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, hneg⟩)
      · exact ⟨⟨(σ i).val, by omega⟩, by simp [f4_rt48, hσ i]⟩
      · refine ⟨⟨(σ i).val + 24, by omega⟩, ?_⟩
        have hlt : ¬ ((σ i).val + 24 < 24) := by omega
        dsimp only [f4_rt48]; rw [dif_neg hlt]
        have hsub : (⟨(σ i).val + 24 - 24, by omega⟩ : Fin 24) = σ i := by ext; dsimp; omega
        rw [hsub, ← hσ i, hneg, neg_neg]
    · rintro ⟨c, rfl⟩
      dsimp [f4_rt48]
      split_ifs with hc
      · exact Or.inl (hpos_in_rng ⟨c.val, hc⟩)
      · right; rw [neg_neg]; exact hpos_in_rng ⟨c.val - 24, by omega⟩
  have hN_anti_pos : ∀ u v : Fin 24, f4_sum_idx ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ > 0 →
      N (f4_pos u) (f4_pos v) = -N (f4_pos v) (f4_pos u) := by
    intro u v hsum
    obtain ⟨w, hw⟩ := (f4_sum_idx_spec ⟨u.val, by omega⟩ ⟨v.val, by omega⟩).1.mp hsum
    have hu_rt : f4_rt48 ⟨u.val, by omega⟩ = f4_pos u := dif_pos u.isLt
    have hv_rt : f4_rt48 ⟨v.val, by omega⟩ = f4_pos v := dif_pos v.isLt
    rw [hu_rt, hv_rt] at hw
    exact (hN _ _ (Or.inl (hpos_in_rng u)) (Or.inl (hpos_in_rng v))
      ((hisRoot_iff _).mpr ⟨w, hw⟩)).1
  have hN_abs_pos : ∀ u v : Fin 24, f4_pair_rank ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = 1 →
      (N (f4_pos u) (f4_pos v)).natAbs = (f4_N0 ⟨u.val, by omega⟩ ⟨v.val, by omega⟩).natAbs := by
    have hcard_eq : ∀ u v : Fin 24, f4_pair_rank ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = 1 →
        1 + ((Finset.range 2).filter (fun d =>
          (f4_is_pos_vec (f4_pos v - (d + 1) • f4_pos u) ||
           f4_is_pos_vec (-(f4_pos v - (d + 1) • f4_pos u))) = true)).card =
        (f4_N0 ⟨u.val, by omega⟩ ⟨v.val, by omega⟩).natAbs := by
      have hc : ((List.finRange 24).all (fun u =>
        (List.finRange 24).all (fun v =>
          if f4_pair_rank ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = 1 then
            decide (1 + ((Finset.range 2).filter (fun d =>
              (f4_is_pos_vec (f4_pos v - (d + 1) • f4_pos u) ||
               f4_is_pos_vec (-(f4_pos v - (d + 1) • f4_pos u))) = true)).card =
              (f4_N0 ⟨u.val, by omega⟩ ⟨v.val, by omega⟩).natAbs)
          else true))) = true := by decide
      intro u v hr
      rw [List.all_eq_true] at hc
      have hu := hc u (List.mem_finRange u); rw [List.all_eq_true] at hu
      have hv := hu v (List.mem_finRange v)
      rwa [ite_eq_left_iff.mpr (fun h => (h hr).elim), decide_eq_true_eq] at hv
    intro u v hr
    have hsum : f4_sum_idx ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ > 0 :=
      (f4_rk1_sum_bdd _ _ hr).1
    obtain ⟨w, hw⟩ := (f4_sum_idx_spec ⟨u.val, by omega⟩ ⟨v.val, by omega⟩).1.mp hsum
    have hu_rt : f4_rt48 ⟨u.val, by omega⟩ = f4_pos u := dif_pos u.isLt
    have hv_rt : f4_rt48 ⟨v.val, by omega⟩ = f4_pos v := dif_pos v.isLt
    rw [hu_rt, hv_rt] at hw
    have habs := (hN _ _ (Or.inl (hpos_in_rng u)) (Or.inl (hpos_in_rng v))
      ((hisRoot_iff _).mpr ⟨w, hw⟩)).2
    rw [habs, ← hcard_eq u v hr]
    congr 2; ext d; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro _
    rw [hisRoot_iff, f4_is_pos_or_neg_iff]
  obtain ⟨eps, heps_pm, heps_lt4, heps_rk1⟩ := f4_eps_exists N hN_anti_pos hN_abs_pos
  let Nfn : Fin 48 → Fin 48 → ℤ := fun c d =>
    if hs : f4_sum_idx c d > 0 then
      let m : Fin 52 := ⟨f4_sum_idx c d + 3, by have := f4_sum_idx_le48 c d; omega⟩
      f4_sgn48 eps c * f4_sgn48 eps d * f4_sgn52 eps m * N (f4_rt48 c) (f4_rt48 d)
    else 0
  have hbr_rel : ∀ m1 m2 m3 : Fin 52,
      f4_mk_br Nfn m1 m2 m3 =
        f4_sgn52 eps m1 * f4_sgn52 eps m2 * f4_sgn52 eps m3 *
          br ((f4_to52 σ).symm m1) ((f4_to52 σ).symm m2) ((f4_to52 σ).symm m3) := by
    intro m1 m2 m3
    have hdef := hbr_def ((f4_to52 σ).symm m1) ((f4_to52 σ).symm m2) ((f4_to52 σ).symm m3)
    dsimp only at hdef
    rw [hdef]
    have hr1 := f4_rt52_to52 a σ hσ ((f4_to52 σ).symm m1)
    have hr2 := f4_rt52_to52 a σ hσ ((f4_to52 σ).symm m2)
    have hr3 := f4_rt52_to52 a σ hσ ((f4_to52 σ).symm m3)
    rw [Equiv.apply_symm_apply] at hr1 hr2 hr3
    have hsym_lt4 : ∀ (m : Fin 52) (hm : m.val < 4), (f4_to52 σ).symm m = Sum.inl ⟨m.val, hm⟩ :=
      fun m hm => (f4_to52 σ).symm_apply_eq.mpr rfl
    have hnot_inl : ∀ (m : Fin 52) (q : Fin 4), ¬ (m.val < 4) → (f4_to52 σ).symm m ≠ Sum.inl q := by
      intro m q hm h; have := congr_arg (fun z => (f4_to52 σ z).val) h
      rw [Equiv.apply_symm_apply] at this; exact hm (this.symm ▸ q.isLt)
    dsimp only [f4_mk_br, f4_br_base]
    by_cases hm1 : m1.val < 4
    · have nh1 : ¬ (4 ≤ m1.val ∧ 4 ≤ m2.val) := by omega
      have hs1 : f4_sgn52 eps m1 = 1 := dif_pos hm1
      rw [dif_neg nh1, dif_pos hm1, hsym_lt4 m1 hm1, hs1]
      by_cases hm2 : m2.val < 4
      · rw [if_pos hm2, hsym_lt4 m2 hm2]; dsimp only; ring
      · rw [if_neg hm2]
        rcases hsym2 : (f4_to52 σ).symm m2 with q2 | ⟨b2, i2⟩
        · exact (hnot_inl m2 q2 hm2 hsym2).elim
        · dsimp only [Sum.elim_inr]
          have heq_l : ((f4_to52 σ).symm m3 = Sum.inr (b2, i2)) ↔ (m3 = m2) := by
            rw [← hsym2]; exact (f4_to52 σ).symm.injective.eq_iff
          simp only [heq_l]
          by_cases hml : m3 = m2
          · subst m3
            simp only [↓reduceIte]
            have hsq := f4_sgn52_sq eps heps_pm m2
            have hr2' : (if b2 then a i2 else -a i2) = f4_rt52 m2 := by
              simpa [hsym2] using hr2
            rw [hr2', f4_B_eq_Bf_ring, f4_B_eq_Bf_ring]
            linear_combination - ((f4_Bf (f4_rt52 m2) (f4_e ⟨m1.val, hm1⟩) + f4_Bf (f4_e ⟨m1.val, hm1⟩) (f4_rt52 m2)) /
              f4_len ⟨m1.val, hm1⟩) * hsq
          · simp [hml]
    · by_cases hm2 : m2.val < 4
      · have nh1 : ¬ (4 ≤ m1.val ∧ 4 ≤ m2.val) := by omega
        have hs2 : f4_sgn52 eps m2 = 1 := dif_pos hm2
        rw [dif_neg nh1, dif_neg hm1, dif_pos hm2, hsym_lt4 m2 hm2, hs2]
        rcases hsym1 : (f4_to52 σ).symm m1 with q1 | ⟨b1, i1⟩
        · exact (hnot_inl m1 q1 hm1 hsym1).elim
        · dsimp only [Sum.elim_inr]
          have heq_l : ((f4_to52 σ).symm m3 = Sum.inr (b1, i1)) ↔ (m3 = m1) := by
            rw [← hsym1]; exact (f4_to52 σ).symm.injective.eq_iff
          simp only [heq_l]
          by_cases hml : m3 = m1
          · subst m3
            simp only [↓reduceIte]
            have hsq := f4_sgn52_sq eps heps_pm m1
            have hr1' : (if b1 then a i1 else -a i1) = f4_rt52 m1 := by
              simpa [hsym1] using hr1
            rw [hr1', f4_B_eq_Bf_ring, f4_B_eq_Bf_ring]
            linear_combination ((f4_Bf (f4_rt52 m1) (f4_e ⟨m2.val, hm2⟩) + f4_Bf (f4_e ⟨m2.val, hm2⟩) (f4_rt52 m1)) /
              f4_len ⟨m2.val, hm2⟩) * hsq
          · simp [hml]
      · have h12 : 4 ≤ m1.val ∧ 4 ≤ m2.val := by omega
        rw [dif_pos h12]
        simp only [hm1, hm2, ↓reduceDIte, ↓reduceIte]
        rcases hsym1 : (f4_to52 σ).symm m1 with q1 | ⟨b1, i1⟩
        · exact (hnot_inl m1 q1 hm1 hsym1).elim
        rcases hsym2 : (f4_to52 σ).symm m2 with q2 | ⟨b2, i2⟩
        · exact (hnot_inl m2 q2 hm2 hsym2).elim
        set c1 : Fin 48 := ⟨m1.val - 4, by omega⟩
        set c2 : Fin 48 := ⟨m2.val - 4, by omega⟩
        have hr1' : (if b1 then a i1 else -a i1) = f4_rt48 c1 := by
          have : f4_rt52 m1 = f4_rt48 c1 := dif_neg hm1
          rw [← this]; simpa [hsym1] using hr1
        have hr2' : (if b2 then a i2 else -a i2) = f4_rt48 c2 := by
          have : f4_rt52 m2 = f4_rt48 c2 := dif_neg hm2
          rw [← this]; simpa [hsym2] using hr2
        simp only [Sum.elim_inr, hr1', hr2']
        have hneg_iff : (f4_rt48 c2 = -f4_rt48 c1) ↔ (c2 = f4_neg48 c1) := by
          have hc : ((List.finRange 48).all (fun x =>
            (List.finRange 48).all (fun y =>
              decide ((f4_veq (f4_rt48 y) (-f4_rt48 x) = true) ↔ (y = f4_neg48 x))))) = true := by decide
          rw [List.all_eq_true] at hc
          have hx := hc c1 (List.mem_finRange c1); rw [List.all_eq_true] at hx
          rw [← f4_veq_iff]
          exact of_decide_eq_true (hx c2 (List.mem_finRange c2))
        simp only [hneg_iff]
        by_cases hneg : c2 = f4_neg48 c1
        · have hcond_f : ¬ (c2 ≠ f4_neg48 c1 ∧ f4_sum_idx c1 c2 > 0 ∧ m3.val = f4_sum_idx c1 c2 + 3) :=
            fun h => h.1 hneg
          rw [if_neg hcond_f, if_pos hneg, if_pos hneg]
          have hsgn12 : f4_sgn52 eps m1 * f4_sgn52 eps m2 = 1 := by
            have heq_sgn : f4_sgn48 eps (f4_neg48 c1) = f4_sgn48 eps c1 := by
              dsimp [f4_sgn48, f4_neg48]; split_ifs <;> (congr 1; ext; dsimp; omega)
            dsimp [f4_sgn52]; rw [dif_neg hm1, dif_neg hm2]
            change f4_sgn48 eps c1 * f4_sgn48 eps c2 = 1
            rw [hneg, heq_sgn]; dsimp only [f4_sgn48]
            rcases heps_pm ⟨c1.val % 24, Nat.mod_lt _ (by decide)⟩ with h1 | h1 <;> rw [h1] <;> rfl
          by_cases hm3 : m3.val < 4
          · rw [dif_pos hm3, hsym_lt4 m3 hm3]
            have hs3 : f4_sgn52 eps m3 = 1 := dif_pos hm3
            rw [hs3, f4_B_eq_Bf_ring]
            dsimp only
            linear_combination - (f4_rt48 c1 ⟨m3.val, hm3⟩ * f4_len ⟨m3.val, hm3⟩ / f4_Bf (f4_rt48 c1) (f4_rt48 c1)) * hsgn12
          · rw [dif_neg hm3]
            rcases hsym3 : (f4_to52 σ).symm m3 with q3 | ⟨b3, i3⟩
            · exact (hnot_inl m3 q3 hm3 hsym3).elim
            · dsimp only; ring
        · rw [if_neg hneg, if_neg hneg]
          have hsum_m3 := (f4_sum_idx_spec c1 c2).2 m3
          rw [if_neg hneg] at hsum_m3
          simp only [hr3, hsum_m3]
          by_cases hsm : f4_sum_idx c1 c2 > 0 ∧ m3.val = f4_sum_idx c1 c2 + 3
          · rw [if_pos ⟨hneg, hsm⟩, if_pos hsm]
            dsimp only [Nfn]; rw [dif_pos hsm.1]
            have hm_eq : (⟨f4_sum_idx c1 c2 + 3, by omega⟩ : Fin 52) = m3 := Fin.ext hsm.2.symm
            rw [hm_eq]
            have hs1 : f4_sgn52 eps m1 = f4_sgn48 eps c1 := dif_neg hm1
            have hs2 : f4_sgn52 eps m2 = f4_sgn48 eps c2 := dif_neg hm2
            rw [← hs1, ← hs2]; try ring
          · rw [if_neg (fun h => hsm h.2), if_neg hsm]; try ring
  have hNfn_anti : ∀ c d : Fin 48, f4_sum_idx c d > 0 → Nfn c d = -Nfn d c := by
    intro c d hs
    have hs_sym : f4_sum_idx d c = f4_sum_idx c d := by
      dsimp [f4_sum_idx]; rw [add_comm]
    have hs' : f4_sum_idx d c > 0 := by omega
    dsimp only [Nfn]
    rw [dif_pos hs, dif_pos hs']
    obtain ⟨w, hw⟩ := (f4_sum_idx_spec c d).1.mp hs
    have hN_cd := (hN _ _ ((hisRoot_iff _).mpr ⟨c, rfl⟩) ((hisRoot_iff _).mpr ⟨d, rfl⟩)
      ((hisRoot_iff _).mpr ⟨w, hw⟩)).1
    have hm_eq : (⟨f4_sum_idx d c + 3, by have := f4_sum_idx_le48 d c; omega⟩ : Fin 52) =
        ⟨f4_sum_idx c d + 3, by have := f4_sum_idx_le48 c d; omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hm_eq, hN_cd]; ring
  have hNfn_extra : ∀ c d : Fin 48, f4_pair_rank c d = 1 → Nfn c d = f4_N0 c d := by
    intro c d hr
    have hbnd := f4_rk1_sum_bdd c d hr
    have hcd_lt : c.val < 24 ∧ d.val < 24 := by
      have hc : ((List.finRange 48).all (fun x =>
        (List.finRange 48).all (fun y =>
          if f4_pair_rank x y = 1 then decide (x.val < 24 ∧ y.val < 24) else true))) = true := by decide
      rw [List.all_eq_true] at hc
      have hx := hc c (List.mem_finRange c); rw [List.all_eq_true] at hx
      have hy := hx d (List.mem_finRange d)
      rwa [ite_eq_left_iff.mpr (fun h => (h hr).elim), decide_eq_true_eq] at hy
    dsimp only [Nfn]
    rw [dif_pos hbnd.1]
    have hex := heps_rk1 c d hr
    dsimp only at hex
    have hrt_c : f4_rt48 c = f4_pos ⟨c.val % 24, Nat.mod_lt _ (by decide)⟩ := by
      dsimp [f4_rt48]; rw [dif_pos hcd_lt.1]; congr 1; ext; dsimp; exact (Nat.mod_eq_of_lt hcd_lt.1).symm
    have hrt_d : f4_rt48 d = f4_pos ⟨d.val % 24, Nat.mod_lt _ (by decide)⟩ := by
      dsimp [f4_rt48]; rw [dif_pos hcd_lt.2]; congr 1; ext; dsimp; exact (Nat.mod_eq_of_lt hcd_lt.2).symm
    have hsgn_m : f4_sgn52 eps ⟨f4_sum_idx c d + 3, by omega⟩ =
        eps ⟨f4_sum_idx c d - 1, by omega⟩ := by
      dsimp [f4_sgn52, f4_sgn48]
      have hnot4 : ¬ (f4_sum_idx c d + 3 < 4) := by omega
      rw [dif_neg hnot4]; congr 1; ext; dsimp
      have hsub : f4_sum_idx c d + 3 - 4 = f4_sum_idx c d - 1 := by omega
      rw [hsub]; exact Nat.mod_eq_of_lt (by omega)
    rw [hrt_c, hrt_d, hsgn_m]; exact hex
  have hNfn_jac : ∀ i j l r : Fin 52, ∑ m : Fin 52,
      (f4_mk_br Nfn i j m * f4_mk_br Nfn m l r +
       f4_mk_br Nfn j l m * f4_mk_br Nfn m i r +
       f4_mk_br Nfn l i m * f4_mk_br Nfn m j r) = 0 := by
    intro i j l r
    have hpull : ∀ m : Fin 52,
        f4_mk_br Nfn i j m * f4_mk_br Nfn m l r +
        f4_mk_br Nfn j l m * f4_mk_br Nfn m i r +
        f4_mk_br Nfn l i m * f4_mk_br Nfn m j r =
        (f4_sgn52 eps i * f4_sgn52 eps j * f4_sgn52 eps l * f4_sgn52 eps r) *
          (br ((f4_to52 σ).symm i) ((f4_to52 σ).symm j) ((f4_to52 σ).symm m) *
             br ((f4_to52 σ).symm m) ((f4_to52 σ).symm l) ((f4_to52 σ).symm r) +
           br ((f4_to52 σ).symm j) ((f4_to52 σ).symm l) ((f4_to52 σ).symm m) *
             br ((f4_to52 σ).symm m) ((f4_to52 σ).symm i) ((f4_to52 σ).symm r) +
           br ((f4_to52 σ).symm l) ((f4_to52 σ).symm i) ((f4_to52 σ).symm m) *
             br ((f4_to52 σ).symm m) ((f4_to52 σ).symm j) ((f4_to52 σ).symm r)) := by
      intro m
      rw [hbr_rel i j m, hbr_rel m l r, hbr_rel j l m, hbr_rel m i r, hbr_rel l i m, hbr_rel m j r]
      have hsq := f4_sgn52_sq eps heps_pm m
      calc _ = (f4_sgn52 eps m * f4_sgn52 eps m) *
          (f4_sgn52 eps i * f4_sgn52 eps j * f4_sgn52 eps l * f4_sgn52 eps r) *
          (br ((f4_to52 σ).symm i) ((f4_to52 σ).symm j) ((f4_to52 σ).symm m) *
             br ((f4_to52 σ).symm m) ((f4_to52 σ).symm l) ((f4_to52 σ).symm r) +
           br ((f4_to52 σ).symm j) ((f4_to52 σ).symm l) ((f4_to52 σ).symm m) *
             br ((f4_to52 σ).symm m) ((f4_to52 σ).symm i) ((f4_to52 σ).symm r) +
           br ((f4_to52 σ).symm l) ((f4_to52 σ).symm i) ((f4_to52 σ).symm m) *
             br ((f4_to52 σ).symm m) ((f4_to52 σ).symm j) ((f4_to52 σ).symm r)) := by ring
      _ = _ := by rw [hsq]; ring
    simp_rw [hpull, ← Finset.mul_sum]
    have hsum_equiv := Equiv.sum_comp (f4_to52 σ).symm (fun b =>
      br ((f4_to52 σ).symm i) ((f4_to52 σ).symm j) b * br b ((f4_to52 σ).symm l) ((f4_to52 σ).symm r) +
      br ((f4_to52 σ).symm j) ((f4_to52 σ).symm l) b * br b ((f4_to52 σ).symm i) ((f4_to52 σ).symm r) +
      br ((f4_to52 σ).symm l) ((f4_to52 σ).symm i) b * br b ((f4_to52 σ).symm j) ((f4_to52 σ).symm r))
    rw [hsum_equiv, hJac, mul_zero]
  refine ⟨σ, eps, hσ, heps_pm, heps_lt4, ?_⟩
  intro x y l
  have heq := f4_mk_br_eq_br52 Nfn hNfn_anti hNfn_extra hNfn_jac
    (f4_to52 σ x) (f4_to52 σ y) (f4_to52 σ l)
  rw [hbr_rel] at heq
  simp only [Equiv.symm_apply_apply, ← f4_sgnJ_eq_sgn52] at heq
  have hx2 := f4_sgnJ_sq σ eps heps_pm x
  have hy2 := f4_sgnJ_sq σ eps heps_pm y
  have hl2 := f4_sgnJ_sq σ eps heps_pm l
  calc br x y l
      = (f4_sgnJ σ eps x * f4_sgnJ σ eps x) * (f4_sgnJ σ eps y * f4_sgnJ σ eps y) *
          (f4_sgnJ σ eps l * f4_sgnJ σ eps l) * br x y l := by rw [hx2, hy2, hl2]; ring
    _ = f4_sgnJ σ eps x * f4_sgnJ σ eps y * f4_sgnJ σ eps l *
          (f4_sgnJ σ eps x * f4_sgnJ σ eps y * f4_sgnJ σ eps l * br x y l) := by ring
    _ = f4_sgnJ σ eps x * f4_sgnJ σ eps y * f4_sgnJ σ eps l *
          f4_br52 (f4_to52 σ x) (f4_to52 σ y) (f4_to52 σ l) := by rw [← heq]

end F4CubicOrbit
