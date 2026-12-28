import Mathlib
import Conjectures.Collatz.FourthUniformExponent.Core
import Conjectures.Collatz.FourthUniformExponent.Concentration

namespace FourthUniformInternal

-- Wide
section
-- Adapted from FourthShortFibre in goldbach-proofs,
-- 4dda73d8231ebb9a5fd1506ede9100964594a6fe, Apache-2.0.
namespace FourthLift.Short

private theorem pickTilt {i H : ℕ} (hi : 0 < i) (hl : 6*i ≤ H) (hu : H ≤ 16000000000000000000000000000000000000000000000000000000000000000000000000000000000*i) :
    ∃ t : ℝ, 94/100 ≤ t ∧ t ≤ 1-1/75000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧ t^3 = 1-(i:ℝ)/H := by
  have hh : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have a : (i:ℝ)/H ≤ 1/6 := by
    apply (div_le_iff₀ hh).mpr
    linarith only [show 6*(i:ℝ) ≤ H by exact_mod_cast hl]
  have b : (1:ℝ)/16000000000000000000000000000000000000000000000000000000000000000000000000000000000 ≤ (i:ℝ)/H := by
    apply (le_div_iff₀ hh).mpr
    linarith only [show (H:ℝ) ≤ 16000000000000000000000000000000000000000000000000000000000000000000000000000000000*(i:ℝ) by exact_mod_cast hu]
  let t := (1-(i:ℝ)/H) ^ ((↑(3:ℕ):ℝ)⁻¹)
  have h : 0 ≤ 1-(i:ℝ)/H := by linarith only [a]
  have e : t^3 = 1-(i:ℝ)/H := Real.rpow_inv_natCast_pow h (by decide)
  refine ⟨t, ?_, ?_, e⟩
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (Real.rpow_nonneg h _)
    rw [e]
    linarith only [a]
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by norm_num)
    rw [e]
    linarith only [b]

private theorem powerLoss {n p : ℕ} {t : ℝ} (ht : 94/100 ≤ t)
    (hu : t < 1) (hp : n ≤ p+4) : t^p ≤ 2*t^n := by
  have h0 : 0 < t := by linarith
  have h : 1 ≤ 2*t^4 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 94/100) ht 4]
  calc
    _ ≤ t^p * (2*t^4) := le_mul_of_one_le_right (by positivity) h
    _ = 2*t^(p+4) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le hu.le hp) (by norm_num)

theorem mergeWide {n k i : ℕ} {A B:ℝ} (_ha : 0 ≤ A) (hb : 0 ≤ B)
    (hk : 5000 ≤ k) (hn : 20*k ≤ n) (hnU : n ≤ 100000000000000000000000000000000000000000000000000000000000000000000000000000000*k) (hi : k ≤ 20*i) (hik : i ≤ k)
    (lower : ((((n + 3*i/2 + i/2)/3).choose i):ℝ) ≤ 100*B)
    (upper : ∀ t : ℝ, 94/100 ≤ t → t < 1 →
      A*t^n ≤ 100*(t*(1-(1-t)/4)*(1/(1-t^3)))^i) :
    A ≤ (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000*(k:ℝ)+1000000)*(1-1/300000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)^i * B := by
  let H := (n + 3*i/2 + i/2)/3
  have hip : 0 < i := by omega
  have hl : 6*i ≤ H := by unfold H; omega
  have hu : H ≤ 16000000000000000000000000000000000000000000000000000000000000000000000000000000000*i := by unfold H; omega
  have hK : (H:ℝ) ≤ 800000000000000000000000000000000000000000000000000000000000000000000000000000000*(k:ℝ) := by exact_mod_cast (show H ≤ 800000000000000000000000000000000000000000000000000000000000000000000000000000000*k by unfold H; omega)
  obtain ⟨t,ht,ht',he⟩ := pickTilt hip hl hu
  have ht0 : 0 < t := by linarith only [ht]
  have ht1 : t < 1 := by linarith only [ht']
  have hm := mode hip (show i < H by omega) ht0 he
  let d := 1-(1-t)/4
  have hd : 0 ≤ d := by unfold d; linarith only [ht]
  have he' : d ≤ 1-1/300000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by unfold d; linarith only [ht']
  have hp := powerLoss (n := n) (p := i+3*(H-i)) ht ht1 (by unfold H; omega)
  have hf : 20000*((H:ℝ)+1) ≤ 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000*k+1000000 := by
    linarith only [hK, Nat.cast_nonneg (α := ℝ) k]
  have hch : (H.choose i:ℝ) ≤ 100*B := lower
  have hmul : 100*((H:ℝ)+1)*(H.choose i:ℝ) ≤ 10000*((H:ℝ)+1)*B := by
    exact (mul_le_mul_of_nonneg_left hch
      (by positivity : (0:ℝ) ≤ 100*((H:ℝ)+1))).trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (show 0 < t^n by positivity)
  calc
    _ ≤ 100*(t*d*(1/(1-t^3)))^i := upper t ht ht1
    _ = 100*(t*d)^i*(1/(1-t^3))^i := by rw [mul_pow (t*d), mul_assoc]
    _ ≤ 100*(t*d)^i*(((H:ℝ)+1) * H.choose i * (t^3)^(H-i)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = 100*((H:ℝ)+1)*H.choose i * d^i * t^(i+3*(H-i)) := by
      rw [mul_pow t d, pow_add, pow_mul]
      ring
    _ ≤ 10000*((H:ℝ)+1)*B * (1-1/300000000000000000000000000000000000000000000000000000000000000000000000000000000000)^i * (2*t^n) :=
      mul_le_mul (mul_le_mul hmul (pow_le_pow_left₀ hd he' i)
        (by positivity) (by positivity)) hp (by positivity) (by positivity)
    _ = 20000*((H:ℝ)+1)*(1-1/300000000000000000000000000000000000000000000000000000000000000000000000000000000000)^i*B*t^n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hf (by positivity)) hb) (by positivity)

end FourthLift.Short


namespace FourthLift
open Finset

private theorem groupPow (i : ℕ) : 2^(3*i/2) ≤ 3^i := by
  have hs : (2^(3*i/2))^2 ≤ (3^i)^2 := by
    calc
      _ = 2^((3*i/2)*2) := (pow_mul _ _ _).symm
      _ ≤ 2^(3*i) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 8^i := by rw [pow_mul, show (2:ℕ)^3 = 8 by decide]
      _ ≤ 9^i := Nat.pow_le_pow_left (by decide) i
      _ = _ := by rw [← pow_mul, Nat.mul_comm i 2, pow_mul, show (3:ℕ)^2 = 9 by decide]
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) hs

private theorem groupRecover {a b w v : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (he : w/a = v/a) (hm : w % b = v % b) : w = v := by
  have lo (x : ℕ) : x/a*a ≤ x := Nat.div_mul_le_self x a
  have up (x : ℕ) : x < x/a*a + a := by
    rw [← Nat.succ_mul]
    exact (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  have uw := up w
  have lw := lo w
  rw [he] at uw lw
  have uv := up v
  have lv := lo v
  apply (show w ≡ v [MOD b] from hm).eq_of_abs_lt
  rw [abs_lt]
  constructor <;> omega

private theorem middleUnique {n h i x v : ℕ} (hp : 2^h ≤ 3^i)
    (hx : K n x = i) (hv : K n v = i)
    (he : R n (x % 2^n) = R n (v % 2^n))
    (hk : K (n+h) x = K (n+h) v) (hz : R (n+h) x = R (n+h) v) :
    R n x = R n v := by
  rw [(block n h x).2, (block n h v).2, hx, hv] at hk
  rw [(block n h x).1, (block n h v).1] at hz
  rw [label, label, hx, hv] at he
  apply groupRecover (by positivity) hp _ he
  rw [← quotient, ← quotient h (R n v), hz, Nat.add_left_cancel hk]

private theorem groupTotal {A : Finset ℕ} {g : ℕ → ℕ × ℕ} {D : Finset (ℕ × ℕ)}
    (hm : ∀ x ∈ A, g x ∈ D) :
    (A.card:ℝ) = ∑ d ∈ D, ((A.filter fun x => g x = d).card:ℝ) := by
  simpa using (sum_fiberwise_of_maps_to (g := g) hm (fun _ => (1:ℝ))).symm

theorem taggedWide {n k i y u : ℕ} (hi : 0 < i) (hik : i ≤ k) (hn : 20*k ≤ n)
    (hl : 3^k < y) (hu : y < 2*3^k) (C : ℝ) (hc : 0 ≤ C)
    (H : ∀ w j z : ℕ, w % 3 ≠ 0 → i ≤ j → j ≤ k → z % 3 ≠ 0 →
      (size (fun _ => True) i n w:ℝ) ≤ C * size (fun _ => True) j (n+3*i/2) z) :
    (entries n y i u:ℝ) ≤ C * (subjects n y).card := by
  let h := 3*i/2
  let g := fun x => (K (n+h) x, R (n+h) x)
  let A := subjects n y
  let E := (row n y i).filter fun x => R n (x % 2^n) = u
  let D := A.image g
  have hA : ∀ x ∈ A, g x ∈ D := fun x hx => mem_image_of_mem g hx
  have hE : ∀ x ∈ E, g x ∈ D :=
    fun x hx => hA x (mem_filter.mp (mem_filter.mp hx).1).1
  have band : A = fiber (fun _ => True) k (2*n) y := bandEq n k y hl hu
  have split (x : ℕ) : R (2*n) x = R (n-h) (R (n+h) x) ∧
      K (2*n) x = K (n+h) x + K (n-h) (R (n+h) x) := by
    have e := block (n+h) (n-h) x
    rw [show n+h+(n-h)=2*n by unfold h; omega] at e
    exact e
  change (E.card:ℝ) ≤ C * (A.card:ℝ)
  rw [groupTotal hE, groupTotal hA, mul_sum]
  refine sum_le_sum fun d _ => ?_
  by_cases hem : (E.filter fun x => g x = d).Nonempty
  · obtain ⟨x,hx⟩ := hem
    obtain ⟨xe,xd⟩ := mem_filter.mp hx
    obtain ⟨xr,xu⟩ := mem_filter.mp xe
    obtain ⟨xa,xi⟩ := mem_filter.mp xr
    have xf : x ∈ fiber (fun _ => True) k (2*n) y := band ▸ (show x ∈ A from xa)
    obtain ⟨_,_,xk,xy⟩ := mem.mp xf
    have xlo : i ≤ K (n+h) x := by rw [(block n h x).2, xi]; omega
    have xhi : K (n+h) x ≤ k := by rw [(split x).2] at xk; omega
    have left : (E.filter fun v => g v = d) ⊆ fiber (fun _ => True) i n (R n x) := by
      intro v hvs
      obtain ⟨ve,vd⟩ := mem_filter.mp hvs
      obtain ⟨vr,vu⟩ := mem_filter.mp ve
      obtain ⟨va,vi⟩ := mem_filter.mp vr
      have vf : v ∈ fiber (fun _ => True) k (2*n) y := band ▸ (show v ∈ A from va)
      have vg := vd.trans xd.symm
      exact mem.mpr ⟨(mem.mp vf).1,trivial,vi,
        middleUnique (groupPow i) vi xi (vu.trans xu.symm)
          (congrArg Prod.fst vg) (congrArg Prod.snd vg)⟩
    have right : fiber (fun _ => True) (K (n+h) x) (n+h) (R (n+h) x) ⊆
        A.filter fun v => g v = d := by
      intro v hv
      obtain ⟨vp,_,vk,vz⟩ := mem.mp hv
      refine mem_filter.mpr ⟨?_,(Prod.ext vk vz).trans xd⟩
      rw [band, mem]
      refine ⟨vp,trivial,?_,?_⟩
      · rw [(split v).2,vk,vz,← (split x).2,xk]
      · rw [(split v).1,vz,← (split x).1,xy]
    have he := H (R n x) (K (n+h) x) (R (n+h) x)
      (indiv _ _ (xi.symm ▸ hi)) xlo xhi (indiv _ _ (hi.trans_le xlo))
    exact (Nat.cast_le.mpr (card_le_card left)).trans
      (he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card right)) hc))
  · rw [not_nonempty_iff_eq_empty.mp hem, card_empty, Nat.cast_zero]
    positivity

end FourthLift


namespace FourthLift.Short
open Finset

private theorem smallWeight {i k : ℕ} (hi : 20*i ≤ k) :
    (k.choose i:ℝ) ≤ (3/2:ℝ)^k := by
  have h8 : (8:ℝ)^i ≤ (4/3:ℝ)^k := by
    calc
      _ ≤ ((4/3:ℝ)^20)^i := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = (4/3:ℝ)^(20*i) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hi
  have h9 : (8:ℝ)^(k-i) * k.choose i ≤ 9^k := by
    have h := single_le_sum (s := range (k+1))
      (f := fun j => (1:ℝ)^j * 8^(k-j) * k.choose j) (fun _ _ => by positivity)
      (show i ∈ range (k+1) from mem_range.mpr (by omega))
    rw [← add_pow, one_pow, one_mul] at h
    norm_num at h
    exact h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 8^k by positivity)
  calc
    _ = (8:ℝ)^i * (8^(k-i) * k.choose i) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (show i ≤ k by omega)]
    _ ≤ (4/3:ℝ)^k * 9^k := mul_le_mul h8 h9 (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num

private theorem shrinkChoice {n k : ℕ} (hn : 20*k ≤ n) :
    ((n+4*k).choose k:ℝ) ≤ (24/37:ℝ)^k * (2*n-3*k).choose k := by
  suffices h : ∀ j ≤ k, ((n+4*k).choose j:ℝ) ≤ (24/37:ℝ)^j * (2*n-3*k).choose j from h k le_rfl
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have step (m : ℕ) :
        (m.choose (j+1):ℝ) * ((j:ℝ)+1) = (m.choose j:ℝ) * ((m-j:ℕ):ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m j
    have fac : ((n+4*k-j:ℕ):ℝ) ≤ (24/37:ℝ) * ((2*n-3*k-j:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) j, show 20*(k:ℝ) ≤ n by exact_mod_cast hn]
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
    rw [step, mul_assoc, step, pow_succ]
    exact (mul_le_mul (ih (by omega)) fac (by positivity) (by positivity)).trans_eq (by ring)

theorem tiny_rowWide {n k i y : ℕ} (hk : 0 < k) (hn : 20*k ≤ n) (hi : 20*i ≤ k)
    (hl : 3^k < y) (hu : y < 2*3^k) (hy : y % 3 ≠ 0) :
    ((row n y i).card:ℝ) ≤ (36/37:ℝ)^k * (subjects n y).card := by
  have hik : i ≤ k := by omega
  have hs : low (2*n) k ≤ wt k * (subjects n y).card := by
    rw [bandEq n k y hl hu]
    exact (ordinary (2*n) k y hy).1
  have hr := (rows n i (k-i) y hy (by rw [Nat.add_sub_of_le hik]; exact bandEq n k y hl hu)).2
  rw [Nat.add_sub_of_le hik] at hr
  have hp : wt k * (row n y i).card ≤ (n+4*k).choose k * k.choose i := by
    rw [Nat.choose_mul hik]
    apply hr.trans
    unfold top
    exact Nat.mul_le_mul (Nat.choose_le_choose _ (by omega)) (Nat.choose_le_choose _ (by omega))
  have hp' : (wt k:ℝ) * (row n y i).card ≤ ((n+4*k).choose k:ℝ) * k.choose i := by
    exact_mod_cast hp
  rw [low] at hs
  have hs' : ((2*n-3*k).choose k:ℝ) ≤ (wt k:ℝ) * (subjects n y).card := by exact_mod_cast hs
  have hw : (0:ℝ) < wt k := by rw [wt,ite_eq_right hk.ne',q]; positivity
  apply le_of_mul_le_mul_left _ hw
  calc
    _ ≤ ((n+4*k).choose k:ℝ) * k.choose i := hp'
    _ ≤ ((24/37:ℝ)^k * (2*n-3*k).choose k) * (3/2:ℝ)^k :=
      mul_le_mul (shrinkChoice hn) (smallWeight hi) (by positivity) (by positivity)
    _ = (36/37:ℝ)^k * (2*n-3*k).choose k := by
      rw [mul_right_comm, ← mul_pow]
      norm_num
    _ ≤ (36/37:ℝ)^k * ((wt k:ℝ) * (subjects n y).card) :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = _ := by ring

end FourthLift.Short



namespace FourthLift.Short

theorem decayWide : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 5000 ≤ N ∧ ∀ k : ℕ, N ≤ k →
    (36/37:ℝ)^k ≤ Real.exp (-(c*k)) ∧ ∀ i : ℕ, k ≤ 20*i →
    (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000*(k:ℝ)+1000000)*(1-1/300000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ)^i ≤ Real.exp (-(c*k)) := by
  refine ⟨1/12000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by norm_num, 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, by norm_num, ?_⟩
  intro k hk
  constructor
  · have h : (36/37:ℝ) ≤ Real.exp (-(1/12000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) :=
      le_trans (by norm_num) (Real.add_one_le_exp _)
    apply (pow_le_pow_left₀ (by norm_num) h k).trans_eq
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  intro i hi
  have hk' : (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) ≤ k := by exact_mod_cast hk
  have hi' : (k:ℝ) ≤ 20*i := by exact_mod_cast hi
  have hpoly : 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000*(k:ℝ)+1000000 ≤ Real.exp ((k:ℝ)/12000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    calc
      _ ≤ ((k:ℝ)/24000000000000000000000000000000000000000000000000000000000000000000000000000000000000+1)^2 := by
        linarith only [hk', mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg k)]
      _ ≤ (Real.exp ((k:ℝ)/24000000000000000000000000000000000000000000000000000000000000000000000000000000000000))^2 :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have he : (1-1/300000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) ≤ Real.exp (-(1/300000000000000000000000000000000000000000000000000000000000000000000000000000000000)) :=
    le_trans (by norm_num) (Real.add_one_le_exp _)
  apply (mul_le_mul hpoly (pow_le_pow_left₀ (by norm_num) he i)
    (pow_nonneg (by norm_num) i) (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hi']

end FourthLift.Short
end

-- Tagged
section
/- SPDX-License-Identifier: Apache-2.0
   The final partition follows FourthLift.tagged in the community
   proof of FourthShortFibre, with a second partition by odd positions. -/
namespace FourthUniform

open Finset FourthLift

def positions (H w : ℕ) := (range H).filter fun t => R t w % 2 = 1

theorem offset_identity (H w : ℕ) :
    2^H * R H w = 3^(K H w) * w + offset (positions H w) := by
  induction H with
  | zero =>
    have hK : K 0 w = 0 := rfl
    have hp : positions 0 w = ∅ := rfl
    rw [hK, hp, pow_zero, pow_zero, one_mul, one_mul, offset, sum_empty, add_zero]
    rfl
  | succ H ih =>
    have he : positions (H+1) w = if R H w % 2 = 1 then
        insert H (positions H w) else positions H w := by
      unfold positions
      rw [range_add_one, filter_insert]
    rw [he, visits, FourthLift.next, pow_succ, mul_assoc]
    by_cases ho : R H w % 2 = 1
    · have ht : 2 * T (R H w) = 3*R H w + 1 := by unfold T; split <;> omega
      rw [ite_eq_left ho, ite_eq_left ho, offset_insert (s := positions H w) (t := H) (fun _ hm =>
        mem_range.mp (mem_filter.mp hm).1), ht, pow_succ]
      rw [show 2^H * (3 * R H w + 1) = 3*(2^H * R H w) + 2^H by ring, ih]
      ring
    · have ht : 2 * T (R H w) = R H w := by unfold T; split <;> omega
      rw [ite_eq_right ho, ite_eq_right ho, add_zero, ht, ih]

theorem offset_residue {n H i r x u z : ℕ}
    (hi : K n x = i) (hu : R n (x % 2^n) = u)
    (hk : K H (R n x) = r) (hz : R H (R n x) = z) :
    (offset (positions H (R n x)) : ZMod (3^(i+r))) =
      ((2^H * z : ℕ) : ZMod (3^(i+r))) - (3^r * u : ℕ) := by
  have he := offset_identity H (R n x)
  have ht := (divide_shift n x).2
  rw [← (divide_shift n x).1, hi, hu] at ht
  rw [hk, hz] at he
  nth_rw 1 [ht] at he
  rw [mul_add, ← mul_assoc, ← pow_add, add_comm r i] at he
  rw [he, Nat.cast_add, Nat.cast_add, Nat.cast_mul (3^(i+r)) _, ZMod.natCast_self,
    zero_mul, add_zero]
  ring

theorem tag_group_card {n H i r u z : ℕ} {E : Finset ℕ} (hi : 0 < i)
    (hE : ∀ x ∈ E, 0 < x ∧ K n x = i ∧ R n (x % 2^n) = u ∧
       K H (R n x) = r ∧ R H (R n x) = z) :
    ∃ B : ℕ, B ≤ H.choose r ∧ (Atom i H r → 6^r * B ≤ H.choose r) ∧
      wt i * E.card ≤ B * top n i := by
  let a : ZMod (3^(i+r)) := ((2^H * z : ℕ) : ZMod (3^(i+r))) - (3^r * u : ℕ)
  let U := ((range H).powersetCard r).filter fun s => (offset s : ZMod (3^(i+r))) = a
  let g (x : ℕ) := positions H (R n x)
  have hg : ∀ x ∈ E, g x ∈ U := by
    intro x hx
    obtain ⟨_,xi,xu,xk,xz⟩ := hE x hx
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨filter_subset _ _, xk⟩, ?_⟩
    exact offset_residue xi xu xk xz
  refine ⟨U.card, ?_, fun h => h a, ?_⟩
  · exact (card_le_card (filter_subset _ _)).trans_eq (by rw [card_powersetCard, card_range])
  have hsum : E.card = ∑ s ∈ U, (E.filter fun x => g x = s).card := by
    simpa using (sum_fiberwise_of_maps_to (g := g) hg (fun _ => (1:ℕ))).symm
  rw [hsum, mul_sum, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro s _
  by_cases hne : (E.filter fun x => g x = s).Nonempty
  · obtain ⟨x,hx⟩ := hne
    obtain ⟨xe,xs⟩ := mem_filter.mp hx
    obtain ⟨_,xi,_,xk,xz⟩ := hE x xe
    have hsub : (E.filter fun v => g v = s) ⊆ fiber (fun _ => True) i n (R n x) := by
      intro v hv
      obtain ⟨ve,vs⟩ := mem_filter.mp hv
      obtain ⟨vp,vi,_,vk,vz⟩ := hE v ve
      refine FourthLift.mem.mpr ⟨vp,trivial,vi,?_⟩
      have h1 := offset_identity H (R n v)
      have h2 := offset_identity H (R n x)
      rw [vk, vz, show positions H (R n v) = s from vs] at h1
      rw [xk, xz, show positions H (R n x) = s from xs] at h2
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^r)
        (Nat.add_right_cancel (h1.symm.trans h2))
    exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans
      (ordinary n i (R n x) (indiv _ _ (xi.symm ▸ hi))).2
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, mul_zero]
    exact Nat.zero_le _


theorem group_bound {n k H i j r u z : ℕ} {E : Finset ℕ}
    (hn : 20*k ≤ n) (hi : k < 20*i) (hj : j ≤ k) (hr : j = i+r)
    (hH : 10^34*k ≤ H) (hα : H*10^45 ≤ n) (hβ : n ≤ 2*10^45*H)
    (hz : z % 3 ≠ 0)
    (hE : ∀ x ∈ E, 0 < x ∧ K n x = i ∧ R n (x % 2^n) = u ∧
       K H (R n x) = r ∧ R H (R n x) = z)
    (hatom : 10^40*r ≤ i → Atom i H r) :
    (E.card : ℝ) ≤ Real.exp (-(k:ℝ)/(400*10^45)) * size (fun _ => True) j (n+H) z := by
  obtain ⟨B,hB,hsmall,hcard⟩ := tag_group_card (by omega) hE
  have he := residue_bound hn hi hj hr hH hα hβ hB (fun h => hsmall (hatom h))
  have lowb := (ordinary (n+H) j z hz).1
  have heq : wt j = 3^r * wt i := by
    have hi0 : 0 < i := by omega
    rw [wt,wt,ite_eq_right (by omega : j ≠ 0),ite_eq_right hi0.ne',q,q,
      show j-1 = r+(i-1) by omega, pow_add]
    ring
  have hpos : (0:ℝ) < wt j := by
    rw [wt, ite_eq_right (by omega : j ≠ 0),q]
    positivity
  apply le_of_mul_le_mul_left _ hpos
  have hfirst : wt j * E.card ≤ 3^r * B * (n+3*i).choose i := by
    rw [heq, mul_assoc, mul_assoc]
    exact Nat.mul_le_mul_left _ hcard
  have hend : ((n+H-3*j).choose j:ℝ) ≤
      (wt j:ℝ) * size (fun _ => True) j (n+H) z := by
    unfold low at lowb
    exact_mod_cast lowb
  refine le_trans ?_ (he.trans ((mul_le_mul_of_nonneg_left hend
      (Real.exp_pos _).le).trans_eq ?_))
  · exact_mod_cast hfirst
  · ring

private theorem taggedTotal {A : Finset ℕ} {g : ℕ → ℕ × ℕ} {D : Finset (ℕ × ℕ)}
    (hm : ∀ x ∈ A, g x ∈ D) :
    (A.card:ℝ) = ∑ d ∈ D, ((A.filter fun x => g x = d).card:ℝ) := by
  simpa using (sum_fiberwise_of_maps_to (g := g) hm (fun _ => (1:ℝ))).symm

theorem long_tagged {n k H i y u : ℕ} (hn : 20*k ≤ n) (hik : i ≤ k) (hi : k < 20*i)
    (hH : 10^34*k ≤ H) (hα : H*10^45 ≤ n) (hβ : n ≤ 2*10^45*H)
    (hl : 3^k < y) (hu : y < 2*3^k) (hAtom : ∀ r, 10^40*r ≤ i → Atom i H r) :
    (entries n y i u:ℝ) ≤ Real.exp (-(k:ℝ)/(400*10^45)) * (subjects n y).card := by
  let h := H
  let C := Real.exp (-(k:ℝ)/(400*10^45))
  have hc := (Real.exp_pos (-(k:ℝ)/(400*10^45))).le
  let g := fun x => (K (n+h) x, R (n+h) x)
  let A := subjects n y
  let E := (row n y i).filter fun x => R n (x % 2^n) = u
  let D := A.image g
  have hA : ∀ x ∈ A, g x ∈ D := fun x hx => mem_image_of_mem g hx
  have hE : ∀ x ∈ E, g x ∈ D :=
    fun x hx => hA x (mem_filter.mp (mem_filter.mp hx).1).1
  have band : A = fiber (fun _ => True) k (2*n) y := bandEq n k y hl hu
  have split (x : ℕ) : R (2*n) x = R (n-h) (R (n+h) x) ∧
      K (2*n) x = K (n+h) x + K (n-h) (R (n+h) x) := by
    have e := block (n+h) (n-h) x
    rw [show n+h+(n-h)=2*n by unfold h; omega] at e
    exact e
  change (E.card:ℝ) ≤ C * (A.card:ℝ)
  rw [taggedTotal hE, taggedTotal hA, mul_sum]
  refine sum_le_sum fun d _ => ?_
  by_cases hem : (E.filter fun x => g x = d).Nonempty
  · obtain ⟨x,hx⟩ := hem
    obtain ⟨xe,xd⟩ := mem_filter.mp hx
    obtain ⟨xr,xu⟩ := mem_filter.mp xe
    obtain ⟨xa,xi⟩ := mem_filter.mp xr
    have xf : x ∈ fiber (fun _ => True) k (2*n) y := band ▸ (show x ∈ A from xa)
    obtain ⟨_,_,xk,xy⟩ := FourthLift.mem.mp xf
    have xlo : i ≤ K (n+h) x := by rw [(block n h x).2, xi]; omega
    have xhi : K (n+h) x ≤ k := by rw [(split x).2] at xk; omega
    let r := K h (R n x)
    have hkr : K (n+h) x = i + r := by rw [(block n h x).2,xi]
    have hxgrp : ∀ v ∈ E.filter (fun v => g v = d), 0 < v ∧ K n v = i ∧
        R n (v % 2^n) = u ∧ K h (R n v) = r ∧ R h (R n v) = R (n+h) x := by
      intro v hvs
      obtain ⟨ve,vd⟩ := mem_filter.mp hvs
      obtain ⟨vr,vu⟩ := mem_filter.mp ve
      obtain ⟨va,vi⟩ := mem_filter.mp vr
      have vf : v ∈ fiber (fun _ => True) k (2*n) y := band ▸ (show v ∈ A from va)
      have vg := vd.trans xd.symm
      have kv : K (n+h) v = K (n+h) x := congrArg Prod.fst vg
      have zv : R (n+h) v = R (n+h) x := congrArg Prod.snd vg
      rw [(block n h v).2,vi,hkr] at kv
      rw [(block n h v).1] at zv
      exact ⟨(FourthLift.mem.mp vf).1,vi,vu,Nat.add_left_cancel kv,zv⟩
    have right : fiber (fun _ => True) (K (n+h) x) (n+h) (R (n+h) x) ⊆
        A.filter fun v => g v = d := by
      intro v hv
      obtain ⟨vp,_,vk,vz⟩ := FourthLift.mem.mp hv
      refine mem_filter.mpr ⟨?_,(Prod.ext vk vz).trans xd⟩
      rw [band, FourthLift.mem]
      refine ⟨vp,trivial,?_,?_⟩
      · rw [(split v).2,vk,vz,← (split x).2,xk]
      · rw [(split v).1,vz,← (split x).1,xy]
    have he := group_bound hn hi xhi hkr hH hα hβ
      (indiv _ _ (by omega : 0 < K (n+h) x)) hxgrp (hAtom r)
    exact he.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card right)) hc)
  · rw [not_nonempty_iff_eq_empty.mp hem, card_empty, Nat.cast_zero]
    exact mul_nonneg hc (by positivity)

end FourthUniform
end

-- Bridge
section
open FourthLift FourthLift.Short Finset
theorem FourthUniform.final_of_atom
    (hAtom : ∀ i H r : ℕ, 0 < r → 10^40 * r ≤ i → i ≤ H → FourthUniform.Atom i H r) : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n k y : ℕ, 0 < k → 20 * k ≤ n → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let S := (I (2 * n)).filter (fun x => U (2 * n) x = y); let E := ((S ×ˢ S).filter (fun w => J n w.1 = J n w.2)).card; 
    0 < S.card ∧ (E : ℝ) / (S.card : ℝ)^2 ≤ C * Real.exp (-c * (k : ℝ)))) := by
  classical
  dsimp only
  obtain ⟨c,hc,N,hN,h⟩ := decayWide
  let d : ℝ := min c (1/(400*10^45))
  have hd : 0 < d := lt_min hc (by positivity)
  let C := Real.exp (d*N)
  have hC : 1 ≤ C := Real.one_le_exp (by positivity)
  refine ⟨d,C,hd,zero_lt_one.trans_le hC,?_⟩
  intro n k y hk hn hl hu hy
  have hf := bandEq n k y hl hu
  let s := (subjects n y).card
  have hs : low (2*n) k ≤ wt k * s := by
    unfold s
    rw [hf]
    exact (ordinary _ _ _ hy).1
  have hpos : 0 < s := Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (Nat.choose_pos (by omega : k ≤ 2*n - 3*k)) hs)
  have hK (x : ℕ) (hx : x ∈ subjects n y) : K (2*n) x = k := by
    rw [hf] at hx
    exact (mem.mp hx).2.2.1
  have hsum : (∑ i ∈ range (k+1), ((row n y i).card:ℝ)) = (s:ℝ) := by
    have hmap : ∀ x ∈ subjects n y, K n x ∈ range (k+1) := by
      intro x hx
      rw [mem_range, ← hK _ hx, two_mul, (block n n x).2]
      omega
    simpa [s,row] using (sum_fiberwise_of_maps_to (g:= K n) hmap (fun _ => (1:ℝ)))
  have hpos' : (0:ℝ) < s := by exact_mod_cast hpos
  let E := ((subjects n y ×ˢ subjects n y).filter
      (fun p => (K n p.1, R n (p.1 % 2^n)) = (K n p.2, R n (p.2 % 2^n)))).card
  refine ⟨hpos, ?_⟩
  change (E:ℝ)/(s:ℝ)^2 ≤ C * Real.exp (-d*(k:ℝ))
  rw [neg_mul]
  by_cases hNk : N ≤ k
  case neg =>
    have hle : E ≤ s^2 := by
      unfold E
      apply (card_filter_le _ _).trans
      rw [card_product, pow_two]
    apply le_trans (b := 1)
    · exact (div_le_one (by positivity)).mpr (by exact_mod_cast hle)
    · unfold C
      rw [← Real.exp_add]
      apply Real.one_le_exp
      have he := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ N by exact_mod_cast le_of_not_ge hNk) hd.le
      linarith only [he]
  have ec : Real.exp (-(c*k)) ≤ Real.exp (-(d*k)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (Nat.cast_nonneg k)))
  let M := Real.exp (-(d*k)) * s
  have bound (i : ℕ) (hi : i ≤ k) (u : ℕ) : (entries n y i u:ℝ) ≤ M := by
    by_cases hh : 20*i ≤ k
    · have hcard : entries n y i u ≤ (row n y i).card := card_filter_le _ _
      exact le_trans (by exact_mod_cast hcard : (entries n y i u:ℝ) ≤ (row n y i).card)
        ((tiny_rowWide hk hn hh hl hu hy).trans
          (mul_le_mul_of_nonneg_right ((h k hNk).1.trans ec) (by positivity)))
    by_cases hnU : n ≤ 10^80*k
    case neg =>
      let H := n / 10^45
      have hH : 10^34*k ≤ H := by unfold H; omega
      have hα : H*10^45 ≤ n := by unfold H; omega
      have hβ : n ≤ 2*10^45*H := by unfold H; omega
      have hsatom (r : ℕ) (hr : 10^40*r ≤ i) : FourthUniform.Atom i H r := by
        by_cases hz : r = 0
        · subst r
          intro a
          rw [pow_zero,one_mul]
          apply (card_filter_le _ _).trans
          rw [card_powersetCard, card_range]
        · exact hAtom i H r (by omega) hr (by omega)
      refine (FourthUniform.long_tagged hn hi (by omega) hH hα hβ hl hu hsatom).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity : (0:ℝ) ≤ s)
      apply Real.exp_le_exp.mpr
      have he := mul_le_mul_of_nonneg_right
        (show d ≤ 1/(400*10^45) from min_le_right _ _) (Nat.cast_nonneg (α := ℝ) k)
      linarith only [he]
    apply taggedWide (by omega) hi hn hl hu _ (Real.exp_pos _).le
    intro w j z hw hij hj hz
    refine le_trans (FourthLift.Short.mergeWide (by positivity) (by positivity) (hN.trans hNk)
      hn hnU (by omega : k ≤ 20*i) hi ?_ ?_)
      (mul_le_mul_of_nonneg_right (((h k hNk).2 i (by omega)).trans ec) (by positivity))
    · have hh' : 20*j ≤ n + 3*i/2 := by omega
      refine le_trans ?_ (sharp_lower (by omega : 100 ≤ j) hh' hz)
      exact_mod_cast chooseMono hh' hij
    · exact fun _ ht htu => sharp_upper ht htu _ _ _ (by omega) hw
  have hE : (∑ i ∈ range (k+1), energy n y i) ≤ Real.exp (-(d*k)) * (s:ℝ)^2 := by
    calc
      _ ≤ ∑ i ∈ range (k+1), ((row n y i).card:ℝ) * M := by
        apply sum_le_sum
        intro i hi
        exact (rowSq n y i).2 _ (bound i (Nat.le_of_lt_succ (mem_range.mp hi)))
      _ = _ := by rw [← sum_mul,hsum]; unfold M; ring
  rw [← splitEnergy n k y hK] at hE
  have hfinal : (E:ℝ) ≤ Real.exp (-(d*k)) * (s:ℝ)^2 := hE
  exact ((div_le_iff₀ (by positivity : (0:ℝ) < (s:ℝ)^2)).mpr hfinal).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le hC)
end

end FourthUniformInternal

theorem Conjectures.Collatz.FourthUniformExponent : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n k y : ℕ, 0 < k → 20 * k ≤ n → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → let S := (I (2 * n)).filter (fun x => U (2 * n) x = y); let E := ((S ×ˢ S).filter (fun w => J n w.1 = J n w.2)).card; 
    0 < S.card ∧ (E : ℝ) / (S.card : ℝ)^2 ≤ C * Real.exp (-c * (k : ℝ)))) := by
  exact FourthUniformInternal.FourthUniform.final_of_atom
    (fun _ _ _ hr hri hiH => FourthUniformInternal.FourthUniform.atom_of_boxes hr hri hiH)
