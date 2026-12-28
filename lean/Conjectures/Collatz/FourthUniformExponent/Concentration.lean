import Mathlib

namespace FourthUniformInternal

-- Offset
section
namespace FourthUniform

open Finset

def offset (s : Finset ℕ) : ℕ :=
  ∑ t ∈ s, 3 ^ (s.filter (fun x => t < x)).card * 2^t

def Atom (i H r : ℕ) : Prop :=
  ∀ a : ZMod (3^(i+r)), 6^r *
    (((Finset.range H).powersetCard r).filter (fun s => (offset s : ZMod (3^(i+r))) = a)).card
      ≤ H.choose r

theorem offset_insert {s : Finset ℕ} {t : ℕ} (ht : ∀ a ∈ s, a < t) :
    offset (insert t s) = 3 * offset s + 2^t := by
  have hts : t ∉ s := fun h => (ht _ h).false
  have hemp : (insert t s).filter (fun x => t < x) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact lt_irrefl _
    · exact not_lt.mpr (ht x hx).le
  unfold offset
  rw [sum_insert hts, hemp, card_empty, pow_zero, one_mul, add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [filter_insert, ite_eq_left (ht x hx), card_insert_of_notMem (by simp [hts]), pow_succ]
  ring

end FourthUniform
end

-- Vandermonde
section
namespace FourthUniform

open Finset

theorem scaled_choice {a b x y j : ℕ}
    (h : ∀ t < j, b * (x-t) ≤ a * (y-t)) :
    b^j * x.choose j ≤ a^j * y.choose j := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos j)
  rw [mul_left_comm, mul_left_comm (j.factorial) (a^j),
    ← Nat.descFactorial_eq_factorial_mul_choose, ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  have hprod := Finset.prod_le_prod (s := Finset.range j)
    (f := fun t => b * (x-t)) (g := fun t => a * (y-t))
    (fun t ht => h t (mem_range.mp ht))
  simpa only [prod_mul_distrib, prod_const, card_range] using hprod

theorem vander_one {x y i r j : ℕ} (h : j = i + r) :
    x.choose i * y.choose r ≤ (x+y).choose j := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (s := Finset.HasAntidiagonal.antidiagonal j)
    (f := fun t => x.choose t.1 * y.choose t.2)
    (fun _ _ => Nat.zero_le _) (show (i,r) ∈ Finset.HasAntidiagonal.antidiagonal j from
      Finset.HasAntidiagonal.mem_antidiagonal.mpr h.symm)

theorem scaled_exp {b a P Q j : ℕ} (hb : 0 < b)
    (h : b^j * P ≤ a^j * Q) (d : ℝ) (hd : (a:ℝ) ≤ (b:ℝ)*(d+1)) :
    (P:ℝ) ≤ Real.exp ((j:ℝ)*d) * (Q:ℝ) := by
  have hab : (a:ℝ) ≤ (b:ℝ)*Real.exp d :=
    hd.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp d) (by positivity))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (b:ℝ)^j by positivity)
  calc
    _ ≤ (a:ℝ)^j * (Q:ℝ) := by exact_mod_cast h
    _ ≤ ((b:ℝ)*Real.exp d)^j * (Q:ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hab _) (by positivity)
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul, mul_assoc]

theorem small_vander {n k H i j r B : ℕ}
    (hkn : 20*k ≤ n) (hi : k < 20*i) (hj : j ≤ k) (hr : j = i+r)
    (hH : 10^34*k ≤ H) (hα : H*10^45 ≤ n) (hβ : n ≤ 2*10^45*H)
    (hs : 6^r * B ≤ H.choose r) :
    (3:ℝ)^r * B * (n + 3*i).choose i ≤
      Real.exp (-(k:ℝ)/(400*10^45)) * ((n+H-3*j).choose j : ℝ) := by
  have hA : H.choose r ≤ 2^r * (3*H/4).choose r := by
    simpa using scaled_choice (x := H) (y := 3*H/4) (j := r) (b := 1) (a := 2)
      (fun t ht => by omega)
  have hB : 3^r * B ≤ (3*H/4).choose r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^r by positivity)
    rw [← mul_assoc, ← mul_pow]
    exact hs.trans hA
  have hV : 3^r * B * (n+3*i).choose i ≤ (n+3*i+3*H/4).choose j := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hB).trans (vander_one hr)
  have hL := scaled_choice (x := n+3*i+3*H/4) (y := n+H-3*j) (j := j)
    (b := 20*10^45) (a := 20*10^45-1) (fun t ht => by omega)
  have hE := scaled_exp (by norm_num) hL (-1/(20*10^45)) (by norm_num)
  have he : (j:ℝ)*(-1/(20*10^45)) ≤ -(k:ℝ)/(400*10^45) := by
    have hj' : (k:ℝ) ≤ 20*j := by exact_mod_cast (show k ≤ 20*j by omega)
    linarith
  exact (show (3:ℝ)^r * B * (n+3*i).choose i ≤ ((n+3*i+3*H/4).choose j:ℝ) by
    exact_mod_cast hV).trans
      (hE.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)))

theorem large_vander {n k H i j r B : ℕ}
    (hkn : 20*k ≤ n) (hi : k < 20*i) (hj : j ≤ k) (hr : j = i+r)
    (hH : 10^34*k ≤ H) (hα : H*10^45 ≤ n)
    (hB : B ≤ H.choose r) (hs : i < 10^40*r) :
    (3:ℝ)^r * B * (n + 3*i).choose i ≤
      Real.exp (-(k:ℝ)/(400*10^45)) * ((n+H-3*j).choose j : ℝ) := by
  have hA : 12^r * B ≤ (12*H).choose r := by
    apply (Nat.mul_le_mul_left _ hB).trans
    simpa using scaled_choice (x := H) (y := 12*H) (j := r) (b := 12) (a := 1)
      (fun t ht => by omega)
  have hV : 4^r * (3^r * B * (n+3*i).choose i) ≤ 1^r * (n+3*i+12*H).choose j := by
    rw [one_pow, one_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_comm]
    exact (Nat.mul_le_mul_left _ hA).trans (vander_one hr)
  have hL := scaled_choice (x := n+3*i+12*H) (y := n+H-3*j) (j := j)
    (b := 10^45) (a := 10^45+12) (fun t ht => by omega)
  have hE := scaled_exp (by norm_num) hL (12/10^45) (by norm_num)
  have hF := scaled_exp (by norm_num) hV (-3/4) (by norm_num)
  have he : (r:ℝ)*(-3/4) + (j:ℝ)*(12/10^45) ≤ -(k:ℝ)/(400*10^45) := by
    have h1 : (k:ℝ) ≤ 20*i := by exact_mod_cast hi.le
    have h2 : (i:ℝ) ≤ 10^40*r := by exact_mod_cast hs.le
    have h3 : (j:ℝ) = i+r := by exact_mod_cast hr
    linarith [Nat.cast_nonneg (α := ℝ) r]
  push_cast at hF
  apply hF.trans
  apply (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le).trans
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)

theorem residue_bound {n k H i j r B : ℕ}
    (hkn : 20*k ≤ n) (hi : k < 20*i) (hj : j ≤ k) (hr : j = i+r)
    (hH : 10^34*k ≤ H) (hα : H*10^45 ≤ n) (hβ : n ≤ 2*10^45*H)
    (hB : B ≤ H.choose r) (hsmall : 10^40*r ≤ i → 6^r * B ≤ H.choose r) :
    (3:ℝ)^r * B * (n + 3*i).choose i ≤
      Real.exp (-(k:ℝ)/(400*10^45)) * ((n+H-3*j).choose j : ℝ) := by
  by_cases hs : 10^40*r ≤ i
  · exact small_vander hkn hi hj hr hH hα hβ (hsmall hs)
  · exact large_vander hkn hi hj hr hH hα hB (by omega)

end FourthUniform
end

-- Occupancy
section
/- A sparse-occupancy subset may be encoded by one point per occupied
   box, padded to a fixed size, then the remaining points in those boxes. -/
namespace FourthUniform

open Finset

theorem singletons_many (S : Finset ℕ) (box : ℕ → ℕ)
    (h : 3*S.card < 4*(S.image box).card) :
    S.card < 2 * ((S.image box).filter (fun b => (S.filter (fun x => box x = b)).card = 1)).card := by
  let n := fun b => (S.filter (fun x => box x = b)).card
  have hsum : (∑ _ ∈ S.image box, (2 : ℕ)) ≤
      ∑ b ∈ S.image box, (n b + if n b = 1 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    have hc : 0 < n (box x) := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    split <;> omega
  have he : ∑ b ∈ S.image box, n b = S.card := (card_eq_sum_card_image box S).symm
  rw [sum_const, smul_eq_mul, sum_add_distrib, he, sum_boole, Nat.cast_id] at hsum
  change S.card < 2 * ((S.image box).filter (fun b => n b = 1)).card
  omega

private theorem pad_representatives (S : Finset ℕ) (box : ℕ → ℕ)
    (p : ℕ) (hlo : (S.image box).card ≤ p) (hhi : p ≤ S.card) :
    ∃ R ⊆ S, R.card = p ∧ ∀ x ∈ S, ∃ t ∈ R, box t = box x := by
  have hsur : Set.SurjOn box (S : Set ℕ) (↑(S.image box)) := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact ⟨x, hx, rfl⟩
  obtain ⟨V, hVS, hinj, him⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsur
  have hv : V.card ≤ p := by rwa [← card_image_of_injOn hinj, him]
  obtain ⟨R, hVR, hRS, he⟩ := exists_subsuperset_card_eq (show V ⊆ S from hVS) hv hhi
  refine ⟨R, hRS, he, ?_⟩
  intro x hx
  have hvx : box x ∈ V.image box := him.symm ▸ mem_image_of_mem box hx
  obtain ⟨t, ht, he'⟩ := mem_image.mp hvx
  exact ⟨t, hVR ht, he'⟩

private theorem occupancy_count (H r L : ℕ) (box : ℕ → ℕ)
    (hbox : ∀ b, ((range H).filter (fun x => box x = b)).card ≤ 2*L) :
    (((range H).powersetCard r).filter (fun S => 4 * (S.image box).card ≤ 3*r)).card ≤
      H.choose (3*r/4) * (2*r*L).choose (r-3*r/4) := by
  let p := 3*r/4
  let q := r-p
  let V (R : Finset ℕ) := R.biUnion (fun t => (range H).filter (fun x => box x = box t))
  let F (R : Finset ℕ) := ((V R).powersetCard q).image (fun T => R ∪ T)
  have hf (R : Finset ℕ) (hR : R ∈ (range H).powersetCard p) :
      (F R).card ≤ (2*r*L).choose q := by
    have he := (mem_powersetCard.mp hR).2
    have hv : (V R).card ≤ 2*r*L := by
      unfold V
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _ ∈ R, 2*L := sum_le_sum fun t _ => hbox (box t)
        _ = 2*p*L := by rw [sum_const, smul_eq_mul, he]; ring
        _ ≤ _ := Nat.mul_le_mul_right L (by dsimp [p]; omega)
    exact card_image_le.trans (by rw [card_powersetCard]; exact Nat.choose_le_choose q hv)
  have hsub : ((range H).powersetCard r).filter (fun S => 4 * (S.image box).card ≤ 3*r) ⊆
      ((range H).powersetCard p).biUnion F := by
    intro S hS
    obtain ⟨hs, hb⟩ := mem_filter.mp hS
    obtain ⟨hrange, hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨R, hRS, hR, hrep⟩ := pad_representatives S box p (by dsimp [p]; omega)
      (by dsimp [p]; omega)
    refine mem_biUnion.mpr ⟨R, mem_powersetCard.mpr ⟨hRS.trans hrange, hR⟩, ?_⟩
    refine mem_image.mpr ⟨S \ R, mem_powersetCard.mpr ⟨?_, ?_⟩, union_sdiff_of_subset hRS⟩
    · intro x hx
      have hxs := (mem_sdiff.mp hx).1
      obtain ⟨t, ht, he⟩ := hrep x hxs
      exact mem_biUnion.mpr ⟨t, ht, mem_filter.mpr ⟨hrange hxs, he.symm⟩⟩
    · rw [card_sdiff_of_subset hRS, hR, hcard]
  exact (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hf).trans
    (by rw [sum_const, smul_eq_mul, card_powersetCard, card_range])))

theorem occupancy_bound (H r L : ℕ) (box : ℕ → ℕ)
    (hL : 10^12 * r * L ≤ H) (hr : 2*r ≤ H)
    (hbox : ∀ b, ((range H).filter (fun x => box x = b)).card ≤ 2*L) :
    100^r * (((range H).powersetCard r).filter (fun S => 4 * (S.image box).card ≤ 3*r)).card ≤
      H.choose r := by
  let p := 3*r/4
  let q := r-p
  have hp : p ≤ r := by dsimp [p]; omega
  have hq : r ≤ 4*q := by dsimp [q, p]; omega
  have hratio : (200^4)^q * (2*r*L).choose q ≤ (H-p).choose q := by
    rw [mul_assoc] at hL
    simpa only [one_pow, one_mul] using scaled_choice
      (x := 2*r*L) (y := H-p) (j := q) (b := 200^4) (a := 1)
      (fun t ht => by rw [mul_assoc 2 r L]; dsimp [q] at ht; omega)
  have hweight : 200^r * (2*r*L).choose q ≤ (H-p).choose q := by
    apply le_trans _ hratio
    rw [← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hq)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^r by positivity)
  rw [← mul_assoc, ← mul_pow]
  apply (Nat.mul_le_mul_left _ (occupancy_count H r L box hbox)).trans
  calc
    200^r * (H.choose p * (2*r*L).choose q) = H.choose p * (200^r * (2*r*L).choose q) :=
      mul_left_comm _ _ _
    _ ≤ H.choose p * (H-p).choose q := Nat.mul_le_mul_left _ hweight
    _ = H.choose r * r.choose p := (Nat.choose_mul hp).symm
    _ ≤ _ := by rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

end FourthUniform
end

-- Boxes
section
namespace FourthUniform

open Finset

private theorem box_partition (H L : ℕ) (hL : 0 < L) (hle : L ≤ H) :
    ∃ box : ℕ → ℕ, Monotone box ∧
      (∀ b, ((range H).filter (fun x => box x = b)).card ≤ 2*L) ∧
      (∀ x < H, L ≤ ((range H).filter (fun y => box y = box x)).card) ∧
      (∀ x < H, ∀ y < H, box x = box y → y < x+2*L) := by
  let last := H/L - 1
  let box := fun x => min (x/L) last
  have he : last+1 = H/L := Nat.sub_add_cancel (Nat.div_pos hle hL)
  have hfirst (x : ℕ) : box x * L ≤ x :=
    (Nat.mul_le_mul_right L (min_le_left _ _)).trans (Nat.div_mul_le_self x L)
  have hlast (x : ℕ) (hx : x < H) : x < (box x + 2)*L := by
    by_cases h : x/L ≤ last
    · rw [show box x = x/L from min_eq_left h]
      exact (Nat.div_lt_iff_lt_mul hL).mp (by omega)
    · rw [show box x = last from min_eq_right (le_of_not_ge h)]
      exact hx.trans ((Nat.div_lt_iff_lt_mul hL).mp (by omega))
  refine ⟨box, fun x y hxy => min_le_min (Nat.div_le_div_right hxy) le_rfl, ?_, ?_, ?_⟩
  · intro b
    have hsub : (range H).filter (fun x => box x = b) ⊆ Ico (b*L) ((b+2)*L) := by
      intro x hx
      obtain ⟨hm, rfl⟩ := mem_filter.mp hx
      exact mem_Ico.mpr ⟨hfirst x, hlast x (mem_range.mp hm)⟩
    apply (card_le_card hsub).trans
    rw [Nat.card_Ico, Nat.add_mul]
    omega
  · intro x _
    have hbx : box x ≤ last := min_le_right _ _
    have hsub : Ico (box x * L) ((box x+1)*L) ⊆
        (range H).filter (fun y => box y = box x) := by
      intro y hy
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hy
      have hyH : y < H := hhi.trans_le
        ((Nat.mul_le_mul_right L (show box x + 1 ≤ H/L by omega)).trans
          (Nat.div_mul_le_self _ _))
      have hyq : y / L = box x := by
        have := (Nat.le_div_iff_mul_le hL).mpr hlo
        have := (Nat.div_lt_iff_lt_mul hL).mpr hhi
        omega
      exact mem_filter.mpr ⟨mem_range.mpr hyH, show min (y/L) last = box x by
        rw [hyq, min_eq_left hbx]⟩
    apply le_trans _ (card_le_card hsub)
    rw [Nat.card_Ico, Nat.add_mul, one_mul]
    omega
  · intro x _ y hy hxy
    have h := hlast y hy
    rw [← hxy, Nat.add_mul] at h
    have := hfirst x
    omega

theorem good_boxes {i H r : ℕ} (hr : 0 < r) (hri : 10^40*r ≤ i) (hiH : i ≤ H) :
    ∃ (L : ℕ) (box : ℕ → ℕ), 0 < L ∧ 4*L+2 ≤ i ∧ 10^12*r*L ≤ H ∧
      (10^26*r ≤ L ∨ H ≤ 2*10^12*r*L) ∧ Monotone box ∧
      (∀ b, ((range H).filter (fun x => box x = b)).card ≤ 2*L) ∧
      (∀ x < H, L ≤ ((range H).filter (fun y => box y = box x)).card) ∧
      (∀ x < H, ∀ y < H, box x = box y → y < x+2*L) := by
  let d := 10^12*r
  let L := min (i/10^12) (H/d)
  have hd : 0 < d := by dsimp [d]; positivity
  have hp : 0 < L := lt_min (by omega) (Nat.div_pos (by dsimp [d]; omega) hd)
  have hsmall : 4*L+2 ≤ i := by
    have h : L ≤ i/10^12 := min_le_left _ _
    omega
  have hsize : d*L ≤ H := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp (min_le_right _ _)
  obtain ⟨box, hbox⟩ := box_partition H L hp (by omega)
  refine ⟨L, box, hp, hsmall, hsize, ?_, hbox⟩
  by_cases h : i/10^12 ≤ H/d
  · left
    rw [show L = i/10^12 from min_eq_left h]
    omega
  · right
    have he : H/d = L := (min_eq_right (le_of_not_ge h)).symm
    have hlt := (Nat.div_lt_iff_lt_mul hd).mp (show H/d < L+1 by omega)
    calc
      H ≤ (L+1)*d := hlt.le
      _ ≤ (2*L)*d := Nat.mul_le_mul_right d (by omega)
      _ = _ := by dsimp [d]; ring

end FourthUniform
end

-- Riesz
section
/-! Exponential concentration of sums of signed real parts of additive
characters on superincreasing frequencies. The bound is uniform in the
modulus, the number of frequencies, and their complex directions. -/

namespace FourthUniform

open Finset ComplexConjugate
noncomputable section
variable {D : ℕ} [NeZero D]

def Separated (s : Finset ℕ) : Prop :=
  ∀ d ∈ s, (∑ e ∈ s.filter (fun e => e < d), e) < d

def phase (u : ℕ → ℂ) (ξ : ZMod D) (d : ℕ) : ℝ :=
  (u d * ZMod.stdAddChar (ξ * (d : ZMod D))).re

def density (s : Finset ℕ) (u : ℕ → ℂ) (t : ℝ) (ξ : ZMod D) : ℝ :=
  ∏ d ∈ s, (1 + t * phase u ξ d)

private theorem split_sep {s : Finset ℕ} {d : ℕ} (hl : ∀ x ∈ s, x < d)
    (hs : Separated (insert d s)) :
    d ∉ s ∧ Separated s ∧ (∑ x ∈ s, x) < d := by
  refine ⟨fun h => (hl d h).false, ?_, ?_⟩
  · intro x hx
    apply lt_of_le_of_lt _ (hs x (mem_insert_of_mem hx))
    exact sum_le_sum_of_subset (filter_subset_filter _ (subset_insert d s))
  · have hsub : s ⊆ (insert d s).filter (fun x => x < d) :=
      fun x hx => mem_filter.mpr ⟨mem_insert_of_mem hx, hl x hx⟩
    exact (sum_le_sum_of_subset hsub).trans_lt (hs d (mem_insert_self _ _))

private theorem density_insert (s : Finset ℕ) (u : ℕ → ℂ) (t : ℝ) (ξ : ZMod D)
    {d : ℕ} (hd : d ∉ s) :
    density (insert d s) u t ξ = (1 + t * phase u ξ d) * density s u t ξ :=
  prod_insert hd

private theorem phase_double (u : ℕ → ℂ) (ξ : ZMod D) (d : ℕ) :
    (phase u ξ d : ℂ) =
      (u d * ZMod.stdAddChar (ξ * (d : ZMod D)) + conj (u d) * ZMod.stdAddChar (-(ξ * (d : ZMod D)))) / 2 := by
  rw [AddChar.map_neg_eq_conj, ← map_mul, Complex.add_conj]
  unfold phase
  push_cast
  ring

private theorem shifted_zero (s : Finset ℕ) (u : ℕ → ℂ) (t : ℝ) (hs : Separated s)
    (a : ℕ) (ha : (∑ d ∈ s, d) < a) (hb : a + (∑ d ∈ s, d) < D) :
    ∑ ξ : ZMod D, ZMod.stdAddChar (ξ * (a : ZMod D)) * (density s u t ξ : ℂ) = 0 := by
  induction s using Finset.induction_on_max generalizing a with
  | empty =>
    simp only [sum_empty, add_zero] at ha hb
    have hne : (a : ZMod D) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff a D).mp (Nat.not_dvd_of_pos_of_lt ha hb)
    simp only [density, prod_empty, Complex.ofReal_one, mul_one,
      AddChar.sum_mulShift (a : ZMod D) (ZMod.isPrimitive_stdAddChar D), hne,
      ite_false, Nat.cast_zero]
  | insert d s hl ih =>
    obtain ⟨hd,hs',_⟩ := split_sep hl hs
    rw [sum_insert hd] at ha hb
    have h0 := ih hs' a (by omega) (by omega)
    have h1 := ih hs' (a+d) (by omega) (by omega)
    have h2 := ih hs' (a-d) (by omega) (by omega)
    let f := fun (b : ℕ) (ξ : ZMod D) => ZMod.stdAddChar (ξ * (b : ZMod D)) * (density s u t ξ : ℂ)
    calc
      _ = ∑ ξ : ZMod D, (f a ξ + (t : ℂ) / 2 * u d * f (a+d) ξ +
              (t : ℂ) / 2 * conj (u d) * f (a-d) ξ) := by
          refine sum_congr rfl fun ξ _ => ?_
          dsimp only [f]
          rw [density_insert _ _ _ _ hd, Complex.ofReal_mul, Complex.ofReal_add,
            Complex.ofReal_one, Complex.ofReal_mul, phase_double, Nat.cast_add,
            Nat.cast_sub (by omega : d ≤ a), mul_add, mul_sub, sub_eq_add_neg,
            AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
          ring
      _ = 0 := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
          dsimp only [f]
          rw [h0, h1, h2]
          ring

theorem density_mass (D : ℕ) [NeZero D] (s : Finset ℕ) (u : ℕ → ℂ) (t : ℝ)
    (hs : Separated s) (hD : (∑ d ∈ s, d) < D) :
    ∑ ξ : ZMod D, density s u t ξ = (D : ℝ) := by
  induction s using Finset.induction_on_max with
  | empty => simp [density, ZMod.card]
  | insert d s hl ih =>
    obtain ⟨hd, hs', hlt⟩ := split_sep hl hs
    rw [sum_insert hd] at hD
    have hf : ∑ ξ : ZMod D, phase u ξ d * density s u t ξ = 0 := by
      have he := congrArg Complex.re
        (congrArg (fun a : ℂ => u d * a) (shifted_zero s u t hs' d hlt hD))
      simpa only [mul_sum, ← mul_assoc, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re, phase] using he
    simp_rw [density_insert s u t _ hd, add_mul, one_mul, mul_assoc t]
    rw [sum_add_distrib, ← mul_sum, hf, mul_zero, add_zero]
    exact ih hs' (by omega)


private theorem lower_log {x : ℝ} (h : -(1/2) ≤ x) : x - 2*x^2 ≤ Real.log (1+x) := by
  have hp : 0 < 1+x := by linarith
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at he
  have hq : x - 2*x^2 ≤ 1 - (1+x)⁻¹ := by
    rw [← one_div, le_sub_comm]
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
  linarith

theorem phase_le_one (u : ℕ → ℂ) (ξ : ZMod D) (d : ℕ) (hu : ‖u d‖ ≤ 1) :
    |phase u ξ d| ≤ 1 := by
  unfold phase
  apply le_trans (Complex.abs_re_le_norm _)
  simpa [norm_mul, ZMod.stdAddChar_apply] using hu

theorem density_lower (s : Finset ℕ) (u : ℕ → ℂ) (t : ℝ) (ξ : ZMod D)
    (hu : ∀ d ∈ s, ‖u d‖ ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    Real.exp (t * (∑ d ∈ s, phase u ξ d) - 2 * t^2 * s.card) ≤ density s u t ξ := by
  have hsum : t * (∑ d ∈ s, phase u ξ d) - 2 * t^2 * s.card =
      ∑ d ∈ s, (t * phase u ξ d - 2 * t^2) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  rw [hsum, Real.exp_sum]
  unfold density
  refine prod_le_prod₀ (fun d _ => (Real.exp_pos _).le) ?_
  intro d hd
  have h0 := abs_le.mp (phase_le_one u ξ d (hu d hd))
  have hm : -(1/2) ≤ t * phase u ξ d := by nlinarith [h0.1]
  have hM : t * phase u ξ d ≤ t := by nlinarith [h0.2]
  have hq : (t * phase u ξ d)^2 ≤ t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM)
      (show 0 ≤ t + t*phase u ξ d by nlinarith [h0.1])]
  rw [← Real.exp_log (show 0 < 1 + t * phase u ξ d by linarith)]
  exact Real.exp_le_exp.mpr ((show t * phase u ξ d - 2 * t^2 ≤
    t * phase u ξ d - 2 * (t * phase u ξ d)^2 by linarith).trans (lower_log hm))

theorem large_phase_count (s : Finset ℕ) (u : ℕ → ℂ) (t a : ℝ)
    (hs : Separated s) (hD : (∑ d ∈ s, d) < D)
    (hu : ∀ d ∈ s, ‖u d‖ ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    (B : Finset (ZMod D)) (hb : ∀ ξ ∈ B, a ≤ ∑ d ∈ s, phase u ξ d) :
    (B.card : ℝ) ≤ D * Real.exp (2*t^2*s.card - t*a) := by
  let b := t*a - 2*t^2*s.card
  rw [show 2*t^2*(s.card : ℝ) - t*a = -b by dsimp [b]; ring, Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  calc
    _ = ∑ _ξ ∈ B, Real.exp b := by simp
    _ ≤ ∑ ξ ∈ B, density s u t ξ := by
      refine sum_le_sum fun ξ hξ => le_trans ?_ (density_lower s u t ξ hu ht ht')
      exact Real.exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left (hb ξ hξ) ht) le_rfl)
    _ ≤ ∑ ξ : ZMod D, density s u t ξ := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
      exact fun ξ _ _ => (Real.exp_pos _).le.trans (density_lower s u t ξ hu ht ht')
    _ = (D : ℝ) := density_mass D s u t hs hD

/-- A fixed assignment of directions to occupied boxes. -/
theorem density_tail (s : Finset ℕ) (u : ℕ → ℂ) (τ m : ℝ)
    (hs : Separated s) (hD : (∑ d ∈ s, d) < D)
    (hu : ∀ d ∈ s, ‖u d‖ ≤ 1) (ht : 0 ≤ τ) (ht' : τ ≤ 1)
    (hm : (s.card : ℝ) ≤ 2 * m)
    (B : Finset (ZMod D)) (hb : ∀ ξ ∈ B, τ*m/16 ≤ ∑ d ∈ s, phase u ξ d) :
    (B.card : ℝ) ≤ D * Real.exp (-(τ^2*m/4096)) := by
  apply le_trans
    (large_phase_count s u (τ/128) (τ*m/16) hs hD hu (by positivity) (by linarith) B hb)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg τ)]

end
end FourthUniform
end

-- Selection
section
/- Keep points with increasing t - 2*u(t) by deleting one point
   whenever the deletions so far number less than 2*u(t). -/
namespace FourthUniform

open Finset

private theorem retain_slots (s : Finset ℕ) (u : ℕ → ℕ) (r : ℕ)
    (hu : ∀ t ∈ s, u t ≤ r) (hmono : MonotoneOn u (s : Set ℕ)) :
    ∃ T ⊆ s, s.card ≤ T.card + 2*r ∧
      (∀ x ∈ T, ∀ y ∈ T, x < y → x + 2*u y < y + 2*u x) ∧
      ∀ m : ℕ, (∀ x ∈ s, x < m) → ∀ x ∈ T, x + s.card < m + T.card + 2*u x := by
  induction s using Finset.induction_on_max generalizing r with
  | empty => exact ⟨∅, by simp⟩
  | insert t s ht ih =>
    have hts : t ∉ s := fun h => (ht t h).false
    have hut := hu t (mem_insert_self _ _)
    obtain ⟨T, hT, hcard, hgap, hbound⟩ := ih (u t) (fun x hx =>
      hmono (mem_insert_of_mem hx) (mem_insert_self _ _) (ht x hx).le)
      (hmono.mono (show (s : Set ℕ) ⊆ (↑(insert t s) : Set ℕ) from subset_insert _ _))
    have hold := hbound t ht
    rw [card_insert_of_notMem hts]
    by_cases h : s.card < T.card + 2*u t
    · refine ⟨T, hT.trans (subset_insert _ _), by omega, hgap, ?_⟩
      intro m hm x hx
      have := hm t (mem_insert_self _ _)
      have := hold x hx
      omega
    · have htt : t ∉ T := fun h' => hts (hT h')
      refine ⟨insert t T, insert_subset_insert t hT, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem htt]
        omega
      · intro x hx y hy hxy
        rcases mem_insert.mp hx with rfl | hxe
        · rcases mem_insert.mp hy with rfl | hye
          · omega
          · have := ht y (hT hye)
            omega
        · rcases mem_insert.mp hy with rfl | hye
          · have := hold x hxe
            omega
          · exact hgap x hxe y hye hxy
      · intro m hm x hx
        rw [card_insert_of_notMem htt]
        have := hm t (mem_insert_self _ _)
        rcases mem_insert.mp hx with rfl | hxe
        · omega
        · have := hold x hxe
          omega

private theorem freq_double (t v a b r start : ℕ)
    (ht : start ≤ t) (htv : t < v) (hgap : t + 2*b < v + 2*a) :
    2 * (3^(r-a) * 2^(t-start)) ≤ 3^(r-b) * 2^(v-start) := by
  have hp : 3^(r-a) ≤ 3^(r-b) * (2^2)^(b-a) := by
    apply le_trans (Nat.pow_le_pow_right (by decide : 0 < 3)
      (show r-a ≤ r-b+(b-a) by omega))
    rw [pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) _)
  calc
    _ = 3^(r-a) * 2^(t-start+1) := by rw [pow_succ]; ring
    _ ≤ (3^(r-b) * (2^2)^(b-a)) * 2^(t-start+1) := Nat.mul_le_mul_right _ hp
    _ ≤ _ := by
      rw [mul_assoc, ← pow_mul, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem sum_doubled (s : Finset ℕ) (hpos : ∀ x ∈ s, 0 < x)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x < y → 2*x ≤ y)
    (N : ℕ) (hn : 0 < N) (hs : ∀ x ∈ s, 2*x ≤ N) :
    (∑ x ∈ s, x) < N := by
  induction s using Finset.induction_on_max generalizing N with
  | empty => simpa using hn
  | insert t s ht ih =>
    have hts : t ∉ s := fun h => (ht t h).false
    have hl := ih (fun x hx => hpos _ (mem_insert_of_mem hx))
      (fun x hx y hy => hd _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy))
      t (hpos _ (mem_insert_self _ _))
      (fun x hx => hd _ (mem_insert_of_mem hx) _ (mem_insert_self _ _) (ht x hx))
    have hu := hs t (mem_insert_self _ _)
    rw [sum_insert hts]
    omega

private theorem power_budget (i L : ℕ) (hL : 4*L+2 ≤ i) : 2^(i+2*L) ≤ 3^i := by
  suffices h : (2^(i+2*L))^2 ≤ (3^i)^2 by
    by_contra! h'
    exact (Nat.pow_lt_pow_left h' (by decide : 2 ≠ 0)).not_ge h
  rw [← pow_mul, ← pow_mul, mul_comm i 2, pow_mul (3 : ℕ) 2 i]
  calc
    2^((i+2*L)*2) ≤ 2^(3*i) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^3)^i := pow_mul _ _ _
    _ ≤ (3^2)^i := Nat.pow_le_pow_left (by decide) _

theorem freq_inj (s : Finset ℕ) (u : ℕ → ℕ) (r start : ℕ)
    (hb : ∀ t ∈ s, start ≤ t) :
    Set.InjOn (fun t => 3^(r-u t)*2^(t-start)) (s : Set ℕ) := by
  have h (a b : ℕ) : (3^a * 2^b : ℕ).factorization 2 = b := by
    rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (fun e =>
        (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow e)), zero_add]
  intro x hx y hy he
  have hh := congrArg (fun n : ℕ => n.factorization 2) he
  dsimp only at hh
  rw [h, h] at hh
  have := hb x hx
  have := hb y hy
  omega

theorem select_frequencies (s : Finset ℕ) (u : ℕ → ℕ) (r i L start : ℕ)
    (hu : ∀ t ∈ s, u t ≤ r) (hb : ∀ t ∈ s, start ≤ t ∧ t < start+i+2*L)
    (hL : 4*L+2 ≤ i) (hmono : MonotoneOn u (s : Set ℕ)) :
    let d := fun t => 3^(r-u t)*2^(t-start)
    ∃ T ⊆ s, s.card ≤ T.card + 2*r ∧ Set.InjOn d (T : Set ℕ) ∧
      Separated (T.image d) ∧ (∑ e ∈ T.image d, e) < 3^(i+r) := by
  intro d
  obtain ⟨T, hT, hcard, hgap, _⟩ := retain_slots s u r hu hmono
  have hp (t : ℕ) : 0 < d t := by dsimp [d]; positivity
  have hd (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) (hxy : x < y) :
      2*d x ≤ d y :=
    freq_double x y (u x) (u y) r start (hb x (hT hx)).1 hxy (hgap x hx y hy hxy)
  have hmon : StrictMonoOn d (T : Set ℕ) := by
    intro x hx y hy hxy
    have := hd x hx y hy hxy
    have := hp x
    omega
  have hpos : ∀ x ∈ T.image d, 0 < x := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    exact hp t
  have him : ∀ x ∈ T.image d, ∀ y ∈ T.image d, x < y → 2*x ≤ y := by
    intro x hx y hy
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    exact fun h => hd t ht v hv ((hmon.lt_iff_lt ht hv).mp h)
  refine ⟨T, hT, hcard, hmon.injOn, ?_, ?_⟩
  · intro y hy
    apply sum_doubled _ (fun x hx => hpos x (mem_filter.mp hx).1)
      (fun x hx z hz => him x (mem_filter.mp hx).1 z (mem_filter.mp hz).1) y (hpos y hy)
    intro x hx
    exact him x (mem_filter.mp hx).1 y hy (mem_filter.mp hx).2
  · apply sum_doubled _ hpos him _ (by positivity)
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have hbt := hb t (hT ht)
    calc
      2 * d t = 3^(r-u t) * 2^(t-start+1) := by dsimp [d]; rw [pow_succ]; ring
      _ ≤ 3^r * 2^(i+2*L) := Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ 3^r * 3^i := Nat.mul_le_mul_left _ (power_budget i L hL)
      _ = _ := by rw [add_comm i, pow_add]

end FourthUniform
end

-- Windows
section
namespace FourthUniform

open Finset
noncomputable section
variable {D : ℕ} [NeZero D] {β : Type} [Fintype β] [DecidableEq β]

def dir : Bool × Bool → ℂ
  | (false, false) => 1
  | (false, true) => -1
  | (true, false) => -Complex.I
  | (true, true) => Complex.I

private theorem dir_norm (z : Bool × Bool) : ‖dir z‖ ≤ 1 := by
  rcases z with ⟨_|_, _|_⟩ <;> simp [dir]

private theorem choose_dir (z : ℂ) : ∃ v, ‖z‖ / 2 ≤ (dir v * z).re := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  by_cases h₁ : |z.im| ≤ |z.re|
  · by_cases h₂ : 0 ≤ z.re
    · refine ⟨(false,false), ?_⟩
      simp only [dir, one_mul]
      linarith [abs_of_nonneg h₂]
    · refine ⟨(false,true), ?_⟩
      simp only [dir, neg_mul, one_mul, Complex.neg_re]
      linarith [abs_of_neg (not_le.mp h₂)]
  · by_cases h₂ : 0 ≤ z.im
    · refine ⟨(true,false), ?_⟩
      simp [dir, Complex.mul_re]
      linarith [abs_of_nonneg h₂]
    · refine ⟨(true,true), ?_⟩
      simp [dir, Complex.mul_re]
      linarith [abs_of_neg (not_le.mp h₂)]

def boxNorm (U : Finset ℕ) (box : ℕ → β) (ξ : ZMod D) : ℝ :=
  ∑ b, ‖∑ d ∈ U.filter (fun d => box d = b), ZMod.stdAddChar (ξ * (d : ZMod D))‖

private theorem orient (U : Finset ℕ) (box : ℕ → β) (ξ : ZMod D) :
    ∃ σ : β → Bool × Bool, boxNorm U box ξ / 2 ≤
      ∑ d ∈ U, phase (fun j => dir (σ (box j))) ξ d := by
  let v := fun b => ∑ d ∈ U.filter (fun d => box d = b), ZMod.stdAddChar (ξ * (d : ZMod D))
  choose σ hσ using fun b : β => choose_dir (v b)
  refine ⟨σ, ?_⟩
  rw [← sum_fiberwise U box (fun d => phase (fun j => dir (σ (box j))) ξ d)]
  unfold boxNorm
  rw [Finset.sum_div]
  refine sum_le_sum fun b _ => (hσ b).trans ?_
  unfold v
  rw [mul_sum, Complex.re_sum]
  exact le_of_eq (sum_congr rfl fun d hd => by simp only [phase, (mem_filter.mp hd).2])

theorem window_tail (U s : Finset ℕ) (box : ℕ → β) (τ m : ℝ)
    (hs : Separated s) (hD : (∑ d ∈ s, d) < D) (hsub : s ⊆ U)
    (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hm : (s.card : ℝ) ≤ 2*m)
    (herr : ((U \ s).card : ℝ) ≤ τ*m/16)
    (B : Finset (ZMod D)) (hb : ∀ ξ ∈ B, τ*m/4 ≤ boxNorm U box ξ) :
    (B.card : ℝ) ≤ 4^(Fintype.card β) * D * Real.exp (-(τ^2*m/4096)) := by
  classical
  let P (σ : β → Bool × Bool) (ξ : ZMod D) (d : ℕ) := phase (fun j => dir (σ (box j))) ξ d
  let A := fun (σ : β → Bool × Bool) =>
    B.filter (fun ξ => τ*m/16 ≤ ∑ d ∈ s, P σ ξ d)
  have hmem : B ⊆ univ.biUnion A := by
    intro ξ hξ
    obtain ⟨σ,hσ⟩ := orient U box ξ
    change boxNorm U box ξ / 2 ≤ ∑ d ∈ U, P σ ξ d at hσ
    have hsmall : ∑ d ∈ U \ s, P σ ξ d ≤ τ*m/16 := by
      calc
        _ ≤ ∑ _d ∈ U \ s, (1 : ℝ) :=
          sum_le_sum fun d _ => (le_abs_self _).trans (phase_le_one _ _ _ (dir_norm _))
        _ ≤ _ := by simpa using herr
    rw [← sum_sdiff hsub] at hσ
    refine mem_biUnion.mpr ⟨σ, mem_univ _, mem_filter.mpr ⟨hξ,?_⟩⟩
    linarith only [hsmall,hσ,hb ξ hξ]
  calc
    _ ≤ (∑ σ, ((A σ).card : ℝ)) := by
      exact_mod_cast (card_le_card hmem).trans card_biUnion_le
    _ ≤ ∑ _σ : β → Bool × Bool, (D : ℝ) * Real.exp (-(τ^2*m/4096)) := by
      refine sum_le_sum fun σ _ => ?_
      exact density_tail s (fun j => dir (σ (box j))) τ m hs hD (fun _ _ => dir_norm _)
        ht ht' hm (A σ) (fun _ h => (mem_filter.mp h).2)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_prod]
      norm_num [mul_assoc]

end
end FourthUniform
end

-- WindowProd
section
namespace FourthUniform

open Finset
noncomputable section
variable {D : ℕ} [NeZero D] {β : Type} [Fintype β] [DecidableEq β]

omit [DecidableEq β] in
theorem product_bound (f : β → ℝ) (t : ℝ) (ht : 0 < t) (hf : ∀ b, 0 ≤ f b)
    (h : (∑ b, f b) ≤ t * Fintype.card β) : (∏ b, f b) ≤ t^Fintype.card β := by
  have hle : ∑ b, (f b / t - 1) ≤ 0 := by
    rw [sum_sub_distrib, ← Finset.sum_div, sub_nonpos, sum_const, card_univ,
      nsmul_eq_mul, mul_one, div_le_iff₀ ht, mul_comm]
    exact h
  have hp : ∏ b, (f b / t) ≤ 1 := by
    calc
      _ ≤ ∏ b, Real.exp (f b / t - 1) := by
        apply prod_le_prod₀ (fun b _ => div_nonneg (hf b) ht.le)
        exact fun b _ => by simpa using (Real.add_one_le_exp (f b / t - 1))
      _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_one_iff.mpr hle
  rw [prod_div_distrib, prod_const, card_univ, div_le_one (by positivity)] at hp
  exact hp

def boxMean (U : Finset ℕ) (box : ℕ → β) (ξ : ZMod D) (b : β) : ℝ :=
  ‖∑ d ∈ U.filter (fun d => box d = b), ZMod.stdAddChar (ξ * (d : ZMod D))‖ /
    ((U.filter (fun d => box d = b)).card : ℝ)

omit [Fintype β] in
theorem boxMean_le_one (U : Finset ℕ) (box : ℕ → β) (ξ : ZMod D) (b : β) :
    boxMean U box ξ b ≤ 1 := by
  unfold boxMean
  let A := U.filter (fun d => box d = b)
  by_cases he : A.card = 0
  · simp [show U.filter (fun d => box d = b) = ∅ from card_eq_zero.mp he]
  apply (div_le_one (show 0 < (A.card : ℝ) by exact_mod_cast Nat.pos_of_ne_zero he)).mpr
  refine (norm_sum_le _ _).trans ?_
  simp [ZMod.stdAddChar_apply,A]

theorem window_product (U s : Finset ℕ) (box : ℕ → β) (r L : ℕ)
    (hs : Separated s) (hD : (∑ d ∈ s, d) < D) (hsub : s ⊆ U)
    (hβ : Fintype.card β ≤ r) (hdense : 10^26*r ≤ Fintype.card β * L)
    (hm : s.card ≤ 2 * (Fintype.card β * L)) (herr : (U \ s).card ≤ 2*r)
    (hlen : ∀ b, L ≤ (U.filter (fun d => box d = b)).card) (hL : 0 < L) :
    ∃ B : Finset (ZMod D), (B.card : ℝ) * 1000^r ≤ D ∧
      ∀ ξ ∉ B, (∏ b, boxMean U box ξ b) ≤ (1/10^8 : ℝ)^(Fintype.card β) := by
  classical
  let m : ℝ := (Fintype.card β : ℝ) * L
  let τ : ℝ := 1 / 10^8
  have ht : 0 < τ := by norm_num [τ]
  have hold : (10:ℝ)^26 * r ≤ m := by dsimp [m]; exact_mod_cast hdense
  let B := univ.filter (fun ξ : ZMod D => τ*m/4 ≤ boxNorm U box ξ)
  refine ⟨B, ?_, ?_⟩
  · have herr' : ((U \ s).card : ℝ) ≤ τ*m/16 := by
      have he : ((U \ s).card : ℝ) ≤ 2*r := by exact_mod_cast herr
      unfold τ
      linarith only [he,hold, Nat.cast_nonneg (α := ℝ) r]
    have hc := window_tail U s box τ m hs hD hsub ht.le (by norm_num [τ])
      (by dsimp [m]; exact_mod_cast hm) herr' B (fun _ h => (mem_filter.mp h).2)
    have hg : 4^(Fintype.card β) * (1000:ℝ)^r ≤ Real.exp (τ^2*m/4096) := by
      calc
        _ ≤ (4 : ℝ)^r * 1000^r :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hβ) (by positivity)
        _ = (4000:ℝ)^r := by rw [← mul_pow]; norm_num
        _ ≤ Real.exp 4000 ^ r := pow_le_pow_left₀ (by norm_num)
          (by linarith only [Real.add_one_le_exp 4000]) _
        _ ≤ _ := by
          rw [← Real.exp_nat_mul, Real.exp_le_exp]
          unfold τ
          linarith only [hold, Nat.cast_nonneg (α := ℝ) r]
    calc
      _ ≤ (4^(Fintype.card β) * (D:ℝ) * Real.exp (-(τ^2*m/4096))) * 1000^r :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (4^(Fintype.card β) * (1000:ℝ)^r) * (D * Real.exp (-(τ^2*m/4096))) := by ring
      _ ≤ Real.exp (τ^2*m/4096) * (D * Real.exp (-(τ^2*m/4096))) :=
        mul_le_mul_of_nonneg_right hg (by positivity)
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; simp
  · intro ξ hξ
    have hn : boxNorm U box ξ < τ*m/4 :=
      lt_of_not_ge (fun h => hξ (mem_filter.mpr ⟨mem_univ _, h⟩))
    apply product_bound _ τ ht (fun b => by unfold boxMean; positivity)
    calc
      _ ≤ boxNorm U box ξ / L := by
        unfold boxNorm boxMean
        rw [Finset.sum_div]
        refine sum_le_sum fun b _ => div_le_div_of_nonneg_left (norm_nonneg _)
          (by exact_mod_cast hL) (by exact_mod_cast hlen b)
      _ ≤ _ := by
        apply (div_le_iff₀ (show (0:ℝ) < L by exact_mod_cast hL)).mpr
        dsimp [m] at hn
        apply hn.le.trans
        rw [← mul_assoc]
        exact div_le_self (by positivity) (by norm_num)

end
end FourthUniform
end

-- DenseWindow
section
namespace FourthUniform

open Finset
noncomputable section
variable {D : ℕ} [NeZero D] {β : Type} [Fintype β] [DecidableEq β]

def rawMean (s : Finset ℕ) (u : ℕ → ℕ) (r : ℕ) (ξ : ZMod D) :=
  ‖∑ t ∈ s, ZMod.stdAddChar (ξ * ((3^(r-u t)*2^t : ℕ) : ZMod D))‖ / (s.card : ℝ)

theorem rawMean_le (s : Finset ℕ) (u : ℕ → ℕ) (r : ℕ) (ξ : ZMod D) :
    rawMean s u r ξ ≤ 1 := by
  unfold rawMean
  by_cases he : s.card = 0
  · simp [card_eq_zero.mp he]
  apply (div_le_one (show (0:ℝ) < s.card by exact_mod_cast Nat.pos_of_ne_zero he)).mpr
  exact (norm_sum_le _ _).trans (by simp [ZMod.stdAddChar_apply])

theorem rawMean_nonneg (s : Finset ℕ) (u : ℕ → ℕ) (r : ℕ) (ξ : ZMod D) :
    0 ≤ rawMean s u r ξ := by unfold rawMean; positivity

theorem dense_window (s : Finset ℕ) (box : ℕ → β) (u : ℕ → ℕ) (r i L start : ℕ)
    (hu : ∀ t ∈ s, u t ≤ r) (hb : ∀ t ∈ s, start ≤ t ∧ t < start+i+2*L)
    (hL : 4*L+2 ≤ i) (hmono : MonotoneOn u (s : Set ℕ))
    (hβ : Fintype.card β ≤ r) (hdense : 10^26*r ≤ Fintype.card β*L)
    (hLp : 0 < L) (hlen : ∀ b, L ≤ (s.filter (fun t => box t = b)).card ∧
      (s.filter (fun t => box t = b)).card ≤ 2*L) :
    ∃ B : Finset (ZMod (3^(i+r))), (B.card : ℝ) * 1000^r ≤ ((3^(i+r) : ℕ) : ℝ) ∧
      ∀ ξ ∉ B, (∏ b, rawMean (s.filter (fun t => box t = b)) u r ξ) ≤
        (1/10^8 : ℝ)^Fintype.card β := by
  let M : ℕ := 3^(i+r)
  have : NeZero M := ⟨by dsimp [M]; positivity⟩
  let d := fun t => 3^(r-u t)*2^(t-start)
  obtain ⟨T,hT,hcard,hTinj,hsep,hmod⟩ :=
    select_frequencies s u r i L start hu hb hL hmono
  have hinj : Set.InjOn d (s : Set ℕ) := freq_inj s u r start (fun t ht => (hb t ht).1)
  let tag := fun n => box (Function.invFunOn d (s : Set ℕ) n)
  let block := fun b => s.filter (fun t => box t = b)
  have hsub : T.image d ⊆ s.image d := image_mono d hT
  have hinjb (b : β) : Set.InjOn d (block b : Set ℕ) :=
    hinj.mono (fun _ hx => (mem_filter.mp hx).1)
  have htag (b : β) : (s.image d).filter (fun n => tag n = b) = (block b).image d := by
    rw [filter_image]
    apply congrArg (Finset.image d)
    refine filter_congr fun x hx => ?_
    dsimp [tag]
    rw [hinj.leftInvOn_invFunOn hx]
  have hm : (T.image d).card ≤ 2 * (Fintype.card β * L) := by
    rw [card_image_of_injOn hTinj]
    apply (card_le_card hT).trans
    calc
      _ = ∑ b, (block b).card := by
        simpa [block] using (sum_fiberwise s box (fun _ => (1:ℕ))).symm
      _ ≤ ∑ _b : β, 2*L := sum_le_sum (fun b _ => (hlen b).2)
      _ = _ := by simp; ring
  have herr : (s.image d \ T.image d).card ≤ 2*r := by
    rw [card_sdiff_of_subset hsub, card_image_of_injOn hinj, card_image_of_injOn hTinj]
    omega
  have hl (b : β) : L ≤ ((s.image d).filter (fun n => tag n = b)).card := by
    rw [htag, card_image_of_injOn (hinjb b)]
    exact (hlen b).1
  obtain ⟨B, hB, hf⟩ := window_product (D := M) (s.image d) (T.image d) tag r L
    hsep hmod hsub hβ hdense hm herr hl hLp
  let shift := fun ξ : ZMod M => ξ * ((2^start : ℕ) : ZMod M)
  have hinjs : Function.Injective shift := by
    have cop : (2^start : ℕ).Coprime M :=
      ((show Nat.Coprime 2 3 by decide).pow_left start).pow_right (i+r)
    exact ((ZMod.isUnit_iff_coprime _ _).mpr cop).mul_left_injective
  let A := univ.filter (fun ξ : ZMod M => shift ξ ∈ B)
  have hle : A.card ≤ B.card :=
    card_le_card_of_injOn shift (fun _ h => (mem_filter.mp h).2) hinjs.injOn
  refine ⟨A, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (by positivity)).trans hB, ?_⟩
  intro ξ hξ
  have hn : shift ξ ∉ B := fun h => hξ (mem_filter.mpr ⟨mem_univ _, h⟩)
  apply le_trans _ (hf (shift ξ) hn)
  refine le_of_eq (prod_congr rfl fun b _ => ?_)
  unfold rawMean boxMean
  rw [htag, sum_image (hinjb b), card_image_of_injOn (hinjb b)]
  refine congrArg (fun x : ℂ => ‖x‖ / ((block b).card : ℝ)) (sum_congr rfl fun t ht => ?_)
  apply congrArg ZMod.stdAddChar
  have hts := (hb t (mem_filter.mp ht).1).1
  dsimp only [d,shift]
  rw [mul_assoc, ← Nat.cast_mul, mul_left_comm (2^start), ← pow_add,
    Nat.add_sub_of_le hts]

end
end FourthUniform
end

-- MultiWindow
section
namespace FourthUniform
open Finset
noncomputable section
variable {β : Type} [Fintype β] [DecidableEq β]

omit [Fintype β] in
private theorem subwindow (Q : β → Finset ℕ) (u : ℕ → ℕ) (r i L start : ℕ)
    (T : Finset β) (hr : 0 < r)
    (hL : 4*L+2 ≤ i) (hLp : 0 < L) (hc : T.card ≤ r)
    (hdense : 10^26*r ≤ T.card*L)
    (hlen : ∀ b, L ≤ (Q b).card ∧ (Q b).card ≤ 2*L)
    (hspan : ∀ b ∈ T, ∀ t ∈ Q b, start ≤ t ∧ t < start+i+2*L)
    (hsep : ∀ b c t, t ∈ Q b → t ∈ Q c → b=c)
    (hu : ∀ b t, t ∈ Q b → u t ≤ r)
    (hmono : ∀ b c t v, t ∈ Q b → v ∈ Q c → t ≤ v → u t ≤ u v) :
    ∃ B : Finset (ZMod (3^(i+r))), (B.card:ℝ)*1000^r ≤ ↑(3^(i+r):ℕ) ∧
      ∀ ξ ∉ B, (∏ b ∈ T, rawMean (Q b) u r ξ) ≤ (1/10^8:ℝ)^T.card := by
  classical
  obtain ⟨b₀,h₀⟩ := card_pos.mp (show 0 < T.card from Nat.pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) hdense))
  let s := T.biUnion Q
  have pick (t : ℕ) : ∃ b : ↥T, t ∈ s → t ∈ Q b.val := by
    by_cases h : t ∈ s
    · obtain ⟨b,hb,hbt⟩ := mem_biUnion.mp h
      exact ⟨⟨b,hb⟩,fun _ => hbt⟩
    · exact ⟨⟨b₀,h₀⟩, fun ht => (h ht).elim⟩
  choose box hb using pick
  have hf (b : ↥T) : s.filter (fun t => box t = b) = Q b.val := by
    ext t
    rw [mem_filter]
    constructor
    · rintro ⟨ht,h⟩
      exact h ▸ hb t ht
    · intro ht
      have hs : t ∈ s := mem_biUnion.mpr ⟨_,b.property,ht⟩
      exact ⟨hs,Subtype.ext (hsep _ _ _ (hb t hs) ht)⟩
  have hcard : Fintype.card ↥T = T.card := Fintype.card_coe T
  obtain ⟨B,hB,good⟩ := dense_window s box u r i L start
    (fun t ht => hu _ _ (hb t ht))
    (fun t ht => hspan _ (box t).property t (hb t ht)) hL
    (fun {t} ht {v} hv le => hmono _ _ _ _ (hb t ht) (hb v hv) le)
    (by rwa [hcard]) (by rwa [hcard]) hLp (fun b => by rw [hf]; exact hlen b.val)
  refine ⟨B,hB,fun ξ hξ => ?_⟩
  have aux := good ξ hξ
  simp only [hf,hcard] at aux
  rw [← prod_attach T (fun b => rawMean (Q b) u r ξ)]
  exact aux

private theorem thin_bound (r i L H : ℕ) (W : Finset ℕ) (f : ℕ → ℕ)
    (hr : 0 < r) (hri : 10^40*r ≤ i) (hLp : 0 < L)
    (hlower : 10^26*r ≤ L ∨ H ≤ 2*10^12*r*L)
    (hsize : W.card*i ≤ 2*H) (hpos : ∀ w ∈ W, 0 < f w) :
    4 * (∑ w ∈ W.filter (fun w => ¬ 10^26*r ≤ f w * L), f w) ≤ r := by
  let A := W.filter (fun w => ¬ 10^26*r ≤ f w * L)
  change 4 * (∑ w ∈ A, f w) ≤ r
  rcases hlower with hl|hl
  · have he : A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      obtain ⟨hm,hn⟩ := mem_filter.mp hw
      exact hn (hl.trans (Nat.le_mul_of_pos_left _ (hpos w hm)))
    simp [he]
  have hs : (∑ w ∈ A, f w) * L ≤ W.card * (10^26*r) := by
    rw [sum_mul]
    apply le_trans (b := ∑ _w ∈ A, 10^26*r)
    · exact sum_le_sum fun w hw => (not_le.mp (mem_filter.mp hw).2).le
    · rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have hi : 0 < i := by omega
  apply Nat.le_of_mul_le_mul_right _ hLp
  apply Nat.le_of_mul_le_mul_right _ hi
  calc
    _ = 4*((∑ w ∈ A, f w)*L)*i := by ring
    _ ≤ 4*(W.card*(10^26*r))*i :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ = 4*(10^26*r)*(W.card*i) := by ring
    _ ≤ 4*(10^26*r)*(2*(2*10^12*r*L)) :=
      Nat.mul_le_mul_left _ (hsize.trans (Nat.mul_le_mul_left 2 hl))
    _ ≤ r*L*(10^40*r) := by
      rw [show 4*(10^26*r)*(2*(2*10^12*r*L)) = r*L*(16*10^38*r) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ hri

theorem multi_window (Q : β → Finset ℕ) (u : ℕ → ℕ) (r i L H : ℕ)
    (hr : 0 < r) (hri : 10^40*r ≤ i) (hiH : i ≤ H)
    (hL : 4*L+2 ≤ i) (hLp : 0 < L)
    (hlower : 10^26*r ≤ L ∨ H ≤ 2*10^12*r*L) (hβ : Fintype.card β ≤ r)
    (hβ' : r ≤ 2*Fintype.card β) (hlen : ∀ b, L ≤ (Q b).card ∧ (Q b).card ≤ 2*L)
    (hdiam : ∀ b x, x ∈ Q b → x < H ∧ ∀ y ∈ Q b, y < x+2*L)
    (hsep : ∀ b c t, t ∈ Q b → t ∈ Q c → b=c)
    (hu : ∀ b t, t ∈ Q b → u t ≤ r)
    (hmono : ∀ b c t v, t ∈ Q b → v ∈ Q c → t ≤ v → u t ≤ u v) :
    ∃ B : Finset (ZMod (3^(i+r))), (B.card:ℝ)*100^r ≤ ↑(3^(i+r):ℕ) ∧
      ∀ ξ ∉ B, (∏ b : β, rawMean (Q b) u r ξ) ≤ (1/100:ℝ)^r := by
  classical
  have hi : 0 < i := by omega
  have hQ (b : β) : (Q b).Nonempty := card_pos.mp (hLp.trans_le (hlen b).1)
  let a := fun b => (Q b).min' (hQ b)
  have ha (b : β) : a b ∈ Q b := min'_mem _ _
  let w := fun b => a b / i
  let W := univ.image w
  let T := fun j => univ.filter (fun b => w b = j)
  let f := fun j => (T j).card
  let dense := fun j => 10^26*r ≤ f j * L
  let J := W.filter dense
  have hβ₀ : (univ : Finset β).card ≤ r := by simpa using hβ
  have hmw (b : β) (_ : b ∈ (univ : Finset β)) : w b ∈ W := mem_image_of_mem _ (mem_univ b)
  have hsize : W.card*i ≤ 2*H := by
    have hw : W ⊆ range (H / i + 1) := by
      intro j hj
      obtain ⟨b,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hdiam b _ (ha b)).1.le))
    have he : W.card ≤ H / i + 1 := (card_le_card hw).trans_eq (card_range _)
    have ht := Nat.mul_le_mul_right i he
    rw [add_mul, one_mul] at ht
    have hd := Nat.div_mul_le_self H i
    omega
  have hpos (j : ℕ) (hj : j ∈ W) : 0 < f j := by
    obtain ⟨b,hb,he⟩ := mem_image.mp hj
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb,he⟩⟩
  have hthin := thin_bound r i L H W f hr hri hLp hlower hsize hpos
  have hsum : (∑ j ∈ W, f j) = Fintype.card β := by
    simpa [f,T] using sum_fiberwise_of_maps_to (g := w) hmw (fun _ => (1:ℕ))
  have hmany : r ≤ 4*(∑ j ∈ J, f j) := by
    have hsplit := sum_filter_add_sum_filter_not W dense f
    unfold J
    unfold dense at *
    omega
  have each (j : ℕ) : ∃ B : Finset (ZMod (3^(i+r))),
      (B.card:ℝ)*1000^r ≤ ↑(3^(i+r):ℕ) ∧ ∀ ξ ∉ B,
      (∏ b ∈ T j, rawMean (Q b) u r ξ) ≤ if dense j then (1/10^8:ℝ)^f j else 1 := by
    by_cases hd : dense j
    · simp only [ite_eq_left hd]
      apply subwindow Q u r i L (i*j) (T j) hr hL hLp
        ((card_filter_le _ _).trans hβ₀) hd hlen _ hsep hu hmono
      intro b hb t ht
      have hw : a b / i = j := (mem_filter.mp hb).2
      rw [← hw]
      refine ⟨(Nat.mul_div_le _ _).trans (min'_le _ _ ht), ?_⟩
      have low := Nat.lt_mul_div_succ (a b) hi
      rw [mul_add, mul_one] at low
      exact (hdiam b _ (ha b)).2 _ ht |>.trans (Nat.add_lt_add_right low _)
    · refine ⟨∅,by simp, fun ξ _ => ?_⟩
      simp only [ite_eq_right hd]
      have hp : (∏ b ∈ T j, rawMean (Q b) u r ξ) ≤ ∏ _b ∈ T j, (1:ℝ) :=
        prod_le_prod₀ (fun _ _ => rawMean_nonneg _ _ _ _) (fun _ _ => rawMean_le _ _ _ _)
      simpa using hp
  choose B hB hgood using each
  refine ⟨W.biUnion B,?_,?_⟩
  · have hcard : W.card ≤ r := card_image_le.trans hβ₀
    have hten : (W.card:ℝ) ≤ 10^r := by
      exact_mod_cast (hcard.trans (Nat.lt_two_pow_self.le.trans
        (Nat.pow_le_pow_left (by decide : 2 ≤ 10) r)))
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10^r by positivity)
    calc
      _ = ((W.biUnion B).card:ℝ)*1000^r := by
        rw [← mul_assoc, mul_comm ((10:ℝ)^r), mul_assoc, ← mul_pow]
        norm_num
      _ ≤ (∑ j ∈ W, ((B j).card:ℝ))*1000^r := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (card_biUnion_le (s := W) (t := B))
      _ ≤ ∑ _j ∈ W, ((3^(i+r):ℕ):ℝ) := by
        rw [sum_mul]
        exact sum_le_sum fun j _ => hB j
      _ = (W.card:ℝ)*((3^(i+r):ℕ):ℝ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hten (by positivity)
  · intro ξ hξ
    rw [← prod_fiberwise_of_maps_to (g:=w) hmw (fun b => rawMean (Q b) u r ξ)]
    calc
      _ ≤ ∏ j ∈ W, (if dense j then (1/10^8:ℝ)^f j else 1) :=
        prod_le_prod₀ (fun j _ => prod_nonneg fun _ _ => rawMean_nonneg _ _ _ _)
          (fun j hj => hgood j ξ (fun ht => hξ (mem_biUnion.mpr ⟨j,hj,ht⟩)))
      _ = (1/10^8:ℝ)^(∑ j ∈ J, f j) := by
        rw [← prod_filter, prod_pow_eq_pow_sum]
      _ = (1/100:ℝ)^(4*(∑ j ∈ J, f j)) := by
        rw [pow_mul]
        norm_num
      _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hmany
end
end FourthUniform
end

-- Conditional
section
namespace FourthUniform

open Finset
noncomputable section
variable {D : ℕ} [NeZero D] {β : Type} [Fintype β] [DecidableEq β]

private theorem character_sum {α : Type} (s : Finset α) (f : α → ZMod D) :
    ZMod.stdAddChar (∑ x ∈ s, f x) = ∏ x ∈ s, ZMod.stdAddChar (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem finite_concentration {α : Type} (S : Finset α) (f : α → ZMod D) (a : ZMod D) :
    ((S.filter (fun x => f x = a)).card : ℝ) * D ≤
    ∑ ξ : ZMod D, ‖∑ x ∈ S, ZMod.stdAddChar (ξ * f x)‖ := by
  have h : (((S.filter (fun x => f x = a)).card : ℂ) * D) =
      ∑ ξ : ZMod D, ZMod.stdAddChar (ξ * (-a)) * (∑ x ∈ S, ZMod.stdAddChar (ξ * f x)) := by
    simp_rw [Finset.mul_sum, ← AddChar.map_add_eq_mul, ← mul_add, neg_add_eq_sub]
    rw [sum_comm]
    simp_rw [fun b : ZMod D => AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar D)]
    simp [sub_eq_zero, ZMod.card, ← Finset.sum_filter]
  have hle := norm_sum_le (univ : Finset (ZMod D))
    (fun ξ => ZMod.stdAddChar (ξ * (-a)) * (∑ x ∈ S, ZMod.stdAddChar (ξ * f x)))
  rw [← h] at hle
  simpa [norm_mul,ZMod.stdAddChar_apply] using hle

private theorem separate_sum (Q : β → Finset ℕ) (u : ℕ → ℕ) (r : ℕ) (ξ : ZMod D) :
    ‖∑ f ∈ Fintype.piFinset Q, ZMod.stdAddChar
      (ξ * ((∑ b, 3^(r-u (f b))*2^(f b) : ℕ) : ZMod D))‖ =
      (∏ b, rawMean (Q b) u r ξ) * (Fintype.piFinset Q).card := by
  let g : β → ℕ → ℂ :=
    fun _ t => ZMod.stdAddChar (ξ * ((3^(r-u t)*2^t : ℕ) : ZMod D))
  have hg (b : β) : ‖∑ t ∈ Q b, g b t‖ = rawMean (Q b) u r ξ * (Q b).card := by
    by_cases h : (Q b).card = 0
    · simp [card_eq_zero.mp h]
    exact (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr h)).symm
  have hp : (∑ f ∈ Fintype.piFinset Q, ZMod.stdAddChar
      (ξ * ((∑ b, 3^(r-u (f b))*2^(f b) : ℕ) : ZMod D))) =
      ∏ b, (∑ t ∈ Q b, g b t) := by
    rw [prod_univ_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [Nat.cast_sum, mul_sum, character_sum]
  rw [hp,norm_prod]
  simp_rw [hg]
  rw [prod_mul_distrib,Fintype.card_piFinset,Nat.cast_prod]
theorem conditional_count (Q : β → Finset ℕ) (u : ℕ → ℕ) (r : ℕ) (hr : 0 < r)
    (a : ZMod D)
    (hgood : ∃ B : Finset (ZMod D), (B.card : ℝ)*100^r ≤ D ∧
      ∀ ξ ∉ B, (∏ b, rawMean (Q b) u r ξ) ≤ (1/100 : ℝ)^r) :
    50^r * ((Fintype.piFinset Q).filter (fun f =>
      ((∑ b, 3^(r-u (f b))*2^(f b) : ℕ) : ZMod D) = a)).card ≤
      (Fintype.piFinset Q).card := by
  obtain ⟨B,hB,hf⟩ := hgood
  let g (ξ : ZMod D) := ∏ b, rawMean (Q b) u r ξ
  have hrest : ∑ ξ : ZMod D, g ξ ≤ (1/50 : ℝ)^r * D := by
    have h1 (ξ : ZMod D) : g ξ ≤ 1 :=
      prod_le_one₀ (fun b _ => rawMean_nonneg _ _ _ _) (fun b _ => rawMean_le _ _ _ _)
    have hc : (B.card : ℝ) ≤ (1/100:ℝ)^r * D := by
      rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < 100^r)).mpr hB
    calc
      _ ≤ ∑ ξ : ZMod D, ((if ξ ∈ B then (1 : ℝ) else 0) + (1/100:ℝ)^r) := by
        refine sum_le_sum fun ξ _ => ?_
        by_cases h : ξ ∈ B
        · rw [ite_eq_left h]
          exact (h1 ξ).trans (le_add_of_nonneg_right (by positivity))
        · rw [ite_eq_right h,zero_add]
          exact hf ξ h
      _ = (B.card : ℝ) + (1/100 : ℝ)^r * D := by
        rw [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, card_univ, ZMod.card]
        simp [mul_comm]
      _ ≤ (1/50 : ℝ)^r * D := by
        have hu := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hr
        rw [pow_one] at hu
        have hb := mul_le_mul_of_nonneg_right hu (show 0 ≤ (1/100 : ℝ)^r * D by positivity)
        rw [← mul_assoc ((2:ℝ)^r), ← mul_pow, show (2:ℝ)*(1/100) = 1/50 by norm_num] at hb
        exact (show (B.card : ℝ) + (1/100:ℝ)^r * D ≤ 2*((1/100:ℝ)^r * D)
          by linarith only [hc]).trans hb
  let f : (β → ℕ) → ZMod D := fun x => ((∑ b, 3^(r-u (x b))*2^(x b) : ℕ) : ZMod D)
  have h := finite_concentration (Fintype.piFinset Q) f a
  dsimp only [f] at h
  simp_rw [separate_sum Q u r] at h
  rw [← sum_mul] at h
  have ht := h.trans (mul_le_mul_of_nonneg_right hrest (Nat.cast_nonneg _))
  rw [mul_right_comm ((1/50 : ℝ)^r)] at ht
  have hx := le_of_mul_le_mul_right ht
    (show 0 < (D : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D))
  rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm] at hx
  exact_mod_cast hx

end
end FourthUniform
end

-- OffsetSplit
section
namespace FourthUniform

open Finset

theorem offset_split (box : ℕ → ℕ) (B R : Finset ℕ)
    (hbox : Monotone box) (hR : ∀ x ∈ R, box x ∉ B) :
    ∃ (u : ℕ → ℕ) (c : ℕ), Monotone u ∧ (∀ t, u t ≤ B.card + R.card) ∧
      ∀ f : B → ℕ, (∀ b, box (f b) = b.val) →
        offset (R ∪ Finset.univ.image f) =
          c + ∑ b, 3^(B.card + R.card - u (f b))*2^(f b) := by
  let u (t : ℕ) := (B.filter (fun b => b ≤ box t)).card +
    (R.filter (fun x => box x ≤ box t)).card
  let c := ∑ x ∈ R, 3^((R.filter (fun y => x < y)).card +
    (B.filter (fun b => box x < b)).card) * 2^x
  refine ⟨u, c, ?_, ?_, ?_⟩
  · intro x y h
    dsimp [u]
    apply Nat.add_le_add <;> apply card_le_card <;> intro a ha <;>
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.trans (hbox h)⟩
  · intro t
    exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)
  intro f hf
  let F := Finset.univ.image f
  have hinj : Function.Injective f := fun a b he =>
    Subtype.ext ((hf a).symm.trans ((congrArg box he).trans (hf b)))
  have him : ∀ x ∈ F, box x ∈ B := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hx
    rw [hf]; exact b.property
  have hdis : Disjoint R F :=
    disjoint_left.mpr (fun x hx hy => hR x hx (him x hy))
  have hb : Set.InjOn box (↑F : Set ℕ) := by
    intro x hx y hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    rw [hf, hf]
    exact fun h => congrArg f (Subtype.ext h)
  have he (x : ℕ) (hx : x ∈ R ∪ F) :
      ((R ∪ F).filter (fun y => x < y)).card =
        (R.filter (fun y => x < y)).card + (B.filter (fun b => box x < b)).card := by
    have heq : (F.filter (fun y => x < y)).image box = B.filter (fun b => box x < b) := by
      ext b
      constructor
      · intro h
        obtain ⟨y, hm, rfl⟩ := mem_image.mp h
        obtain ⟨hy, hxy⟩ := mem_filter.mp hm
        refine mem_filter.mpr ⟨him y hy, lt_of_le_of_ne (hbox hxy.le) ?_⟩
        intro he
        rcases mem_union.mp hx with hr | hfx
        · exact hR x hr (he.symm ▸ him y hy)
        · exact hxy.ne (hb hfx hy he)
      · intro h
        obtain ⟨hb', hlt⟩ := mem_filter.mp h
        let j : B := ⟨b, hb'⟩
        refine mem_image.mpr ⟨f j, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j), ?_⟩, hf j⟩
        exact hbox.reflect_lt (show box x < box (f j) by rw [hf]; exact hlt)
    rw [filter_union, card_union_of_disjoint
      (hdis.mono (filter_subset _ _) (filter_subset _ _)), ← heq]
    rw [card_image_of_injOn (hb.mono (show ↑(F.filter (fun y => x < y)) ⊆ (↑F : Set ℕ)
      from filter_subset _ _))]
  change offset (R ∪ F) = _
  rw [offset, sum_union hdis]
  congr 1
  · apply sum_congr rfl
    intro x hx
    rw [he x (mem_union_left _ hx)]
  · unfold F at *
    rw [sum_image hinj.injOn]
    apply sum_congr rfl
    intro j _
    have hj : f j ∈ Finset.univ.image f := mem_image_of_mem _ (mem_univ j)
    rw [he _ (mem_union_right _ hj)]
    have heq : R.filter (fun y => f j < y) = R.filter (fun y => box (f j) < box y) := by
      apply filter_congr
      intro y hy
      constructor
      · intro ht
        refine lt_of_le_of_ne (hbox ht.le) ?_
        intro he
        exact hR y hy (he ▸ him _ hj)
      · exact hbox.reflect_lt
    rw [heq]
    have h1 := card_filter_add_card_filter_not (s := B) (fun b => b ≤ box (f j))
    have h2 := card_filter_add_card_filter_not (s := R) (fun y => box y ≤ box (f j))
    simp only [not_le] at h1 h2
    have hpow : (R.filter (fun y => box (f j) < box y)).card +
        (B.filter (fun b => box (f j) < b)).card = B.card + R.card - u (f j) := by
      dsimp [u]
      omega
    rw [hpow]

end FourthUniform
end

-- Partition
section
namespace FourthUniform

open Finset

def lone (box : ℕ → ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S.image box).filter (fun b => (S.filter (fun x => box x = b)).card = 1)

def fixedPart (box : ℕ → ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun x => box x ∉ lone box S)

def profile (box : ℕ → ℕ) (S : Finset ℕ) : Finset ℕ × Finset ℕ :=
  (lone box S, fixedPart box S)

def choices (box : ℕ → ℕ) (H : ℕ) (B : Finset ℕ) :=
  Fintype.piFinset fun b : B => (range H).filter (fun x => box x = b.val)

def rebuild (R : Finset ℕ) {B : Finset ℕ} (f : B → ℕ) : Finset ℕ := R ∪ univ.image f

variable {S B R : Finset ℕ} {box : ℕ → ℕ} {H : ℕ} {f : B → ℕ}

theorem mem_lone {b : ℕ} : b ∈ lone box S ↔ (S.filter fun x => box x = b).card = 1 := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.filter fun x => box x = b).card by omega)
  exact mem_image.mpr ⟨x,mem_filter.mp hx⟩

theorem fixed_excl {x : ℕ} (hx : x ∈ fixedPart box S) : box x ∉ lone box S :=
  (mem_filter.mp hx).2

theorem chosen (hf : f ∈ choices box H B) (b : B) : f b ∈ range H ∧ box (f b) = b.val :=
  mem_filter.mp (Fintype.mem_piFinset.mp hf b)

theorem rebuild_card (hR : ∀ x ∈ R, box x ∉ B) (hf : f ∈ choices box H B) :
    (rebuild R f).card = B.card + R.card := by
  have hd : Disjoint R (univ.image f) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    apply hR _ hx
    rw [(chosen hf b).2]
    exact b.property
  have hj : Function.Injective f := by
    intro b c hbc
    apply Subtype.ext
    rw [← (chosen hf b).2, ← (chosen hf c).2,hbc]
  rw [rebuild, card_union_of_disjoint hd, card_image_of_injective _ hj, card_univ,
    Fintype.card_coe, add_comm]

theorem selected_singleton (hR : ∀ x ∈ R, box x ∉ B) (hf : f ∈ choices box H B)
    (b : B) : (rebuild R f).filter (fun x => box x = b.val) = {f b} := by
  ext x
  rw [mem_filter,mem_singleton]
  constructor
  · rintro ⟨hx, he⟩
    rcases mem_union.mp hx with h | h
    · exact (hR _ h (he.symm ▸ b.property)).elim
    obtain ⟨c,_,rfl⟩ := mem_image.mp h
    exact congrArg f (Subtype.ext ((chosen hf c).2.symm.trans he))
  · rintro rfl
    exact ⟨mem_union_right _ (mem_image_of_mem f (mem_univ b)),(chosen hf b).2⟩

theorem rebuild_inj (hR : ∀ x ∈ R, box x ∉ B) :
    Set.InjOn (@rebuild R B) (choices box H B : Set (B → ℕ)) := by
  intro f hf g hg e
  funext b
  have h := selected_singleton hR hf b
  rw [e, selected_singleton hR hg b] at h
  exact (singleton_inj.mp h).symm

theorem recover (hS : S ⊆ range H) (hB : lone box S = B) (hR : fixedPart box S = R) :
    ∃ f ∈ choices box H B, rebuild R f = S := by
  have hu (b : B) : ∃ x, (S.filter fun x => box x = b.val) = {x} :=
    card_eq_one.mp (mem_lone.mp (by rw [hB]; exact b.property))
  choose f hf using hu
  have hp (b : B) : f b ∈ S ∧ box (f b) = b.val :=
    mem_filter.mp (by rw [hf b]; exact mem_singleton_self _)
  refine ⟨f, Fintype.mem_piFinset.mpr (fun b => mem_filter.mpr ⟨hS (hp b).1, (hp b).2⟩), ?_⟩
  rw [← hR]
  ext x
  rw [rebuild, mem_union, fixedPart, mem_filter, hB]
  constructor
  · rintro (h | h)
    · exact h.1
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact (hp b).1
  · intro hx
    by_cases h : box x ∈ B
    · let b : B := ⟨box x,h⟩
      have hmem : x ∈ S.filter (fun y => box y = b.val) := mem_filter.mpr ⟨hx,rfl⟩
      rw [hf b, mem_singleton] at hmem
      exact Or.inr (mem_image.mpr ⟨b,mem_univ _,hmem.symm⟩)
    · exact Or.inl ⟨hx,h⟩

end FourthUniform
end

-- Extra
section
namespace FourthUniform

open Finset

theorem rebuild_profile {S B R : Finset ℕ} {box : ℕ → ℕ} {H : ℕ} {f : B → ℕ}
    (hB : lone box S = B) (hR : fixedPart box S = R) (hf : f ∈ choices box H B) :
    profile box (rebuild R f) = profile box S := by
  have hfix : ∀ x ∈ R, box x ∉ B := by
    intro x hx
    rw [← hB]
    exact fixed_excl (hR.symm ▸ hx)
  have hfree : ∀ x ∈ univ.image f, box x ∈ B := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hx
    rw [(chosen hf b).2]
    exact b.property
  have hnew : lone box (rebuild R f) = B := by
    ext b
    rw [mem_lone]
    by_cases hb : b ∈ B
    · have e : (rebuild R f).filter (fun x => box x = b) = {f ⟨b, hb⟩} :=
        selected_singleton hfix hf ⟨b, hb⟩
      simp [e, hb]
    · have e : (rebuild R f).filter (fun x => box x = b) =
          S.filter (fun x => box x = b) := by
        ext x
        rw [mem_filter, mem_filter]
        constructor
        · rintro ⟨hx, he⟩
          rcases mem_union.mp hx with h | h
          · rw [← hR] at h
            exact ⟨(mem_filter.mp h).1, he⟩
          · exact (hb (he ▸ hfree x h)).elim
        · rintro ⟨hx, he⟩
          refine ⟨mem_union_left _ ?_, he⟩
          rw [← hR, fixedPart, mem_filter, hB, he]
          exact ⟨hx, hb⟩
      rw [e, ← mem_lone, hB]
  have hre : fixedPart box (rebuild R f) = R := by
    ext x
    rw [fixedPart, mem_filter, hnew]
    constructor
    · rintro ⟨hx, hbox⟩
      exact (mem_union.mp hx).resolve_right (fun h => hbox (hfree x h))
    · exact fun h => ⟨mem_union_left _ h, hfix x h⟩
  rw [profile, profile, hnew, hB, hre, hR]

end FourthUniform
end

-- Slice
section
namespace FourthUniform

open Finset

theorem slice_count (box : ℕ → ℕ) (B R : Finset ℕ) (Q : B → Finset ℕ)
    (r i L H : ℕ) (a : ZMod (3^(i+r)))
    (hr : 0 < r) (hri : 10^40*r ≤ i) (hiH : i ≤ H)
    (hL : 4*L+2 ≤ i) (hLp : 0 < L)
    (hlower : 10^26*r ≤ L ∨ H ≤ 2*10^12*r*L)
    (hcard : B.card + R.card = r) (hbig : r ≤ 2*B.card)
    (hbox : Monotone box) (hR : ∀ x ∈ R, box x ∉ B)
    (hq : ∀ b t, t ∈ Q b → box t = b.val)
    (hlen : ∀ b, L ≤ (Q b).card ∧ (Q b).card ≤ 2*L)
    (hdiam : ∀ b x, x ∈ Q b → x < H ∧ ∀ y ∈ Q b, y < x+2*L) :
    50^r * ((Fintype.piFinset Q).filter (fun f =>
      (offset (R ∪ univ.image f) : ZMod (3^(i+r))) = a)).card ≤
      (Fintype.piFinset Q).card := by
  obtain ⟨u, c, hmon, hu, he⟩ := offset_split box B R hbox hR
  rw [hcard] at hu he
  have hβ : Fintype.card ↥B = B.card := Fintype.card_coe B
  have hfreq := multi_window Q u r i L H hr hri hiH hL hLp hlower
    (by rw [hβ]; omega) (by rwa [hβ]) hlen hdiam
    (fun b d t ht hv => Subtype.ext ((hq b t ht).symm.trans (hq d t hv)))
    (fun _ t _ => hu t) (fun _ _ _ _ _ _ h => hmon h)
  have hcond := conditional_count Q u r hr (a - (c : ZMod (3^(i+r)))) hfreq
  apply le_trans _ hcond
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro f hf
  obtain ⟨hp, ha⟩ := mem_filter.mp hf
  have ht (b : ↥B) := hq b (f b) (Fintype.mem_piFinset.mp hp b)
  rw [he f ht, Nat.cast_add] at ha
  refine mem_filter.mpr ⟨hp, ?_⟩
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans ha)

end FourthUniform
end

-- Counting
section
namespace FourthUniform

open Finset

theorem profile_bound {i H r L : ℕ} {box : ℕ → ℕ}
    (hr : 0 < r) (hri : 10^40*r ≤ i) (hiH : i ≤ H)
    (hL : 4*L+2 ≤ i) (hLp : 0 < L)
    (hlower : 10^26*r ≤ L ∨ H ≤ 2*10^12*r*L) (hbox : Monotone box)
    (hupper : ∀ b, ((range H).filter (fun x => box x = b)).card ≤ 2*L)
    (hlen : ∀ x < H, L ≤ ((range H).filter (fun y => box y = box x)).card)
    (hdiam : ∀ x < H, ∀ y < H, box x = box y → y < x+2*L)
    (a : ZMod (3^(i+r))) {S : Finset ℕ}
    (hS : S ∈ (range H).powersetCard r) (hgood : 3*r < 4*(S.image box).card)
    {E : Finset (Finset ℕ)}
    (hE : ∀ T ∈ E, T ⊆ range H ∧ profile box T = profile box S ∧
      (offset T : ZMod (3^(i+r))) = a) :
    50^r * E.card ≤ (((range H).powersetCard r).filter
      (fun T => profile box T = profile box S)).card := by
  let B := lone box S
  let R := fixedPart box S
  let Q (b : B) := (range H).filter (fun x => box x = b.val)
  have hR : ∀ x ∈ R, box x ∉ B := fun _ hx => fixed_excl hx
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hS
  obtain ⟨f,hf,hfS⟩ := recover hsub (show lone box S = B from rfl)
    (show fixedPart box S = R from rfl)
  have hsum : B.card + R.card = r :=
    (rebuild_card hR hf).symm.trans ((congrArg Finset.card hfS).trans hcard)
  have hbig : r ≤ 2*B.card := by
    rw [← hcard] at hgood ⊢
    exact (singletons_many S box hgood).le
  have hlen' (b : B) : L ≤ (Q b).card ∧ (Q b).card ≤ 2*L := by
    refine ⟨?_, hupper b.val⟩
    have hb : b.val ∈ S.image box := (mem_filter.mp b.property).1
    obtain ⟨x,hx,hxe⟩ := mem_image.mp hb
    unfold Q
    rw [← hxe]
    exact hlen x (mem_range.mp (hsub hx))
  have hd (b : B) (x : ℕ) (hx : x ∈ Q b) : x < H ∧ ∀ y ∈ Q b, y < x + 2*L := by
    obtain ⟨hxr,hxb⟩ := mem_filter.mp hx
    refine ⟨mem_range.mp hxr, fun y hy => ?_⟩
    obtain ⟨hyr,hyb⟩ := mem_filter.mp hy
    exact hdiam _ (mem_range.mp hxr) _ (mem_range.mp hyr) (hxb.trans hyb.symm)
  have hs := slice_count box B R Q r i L H a hr hri hiH hL hLp hlower hsum hbig hbox hR
    (fun _ _ hx => (mem_filter.mp hx).2) hlen' hd
  let hit := (choices box H B).filter (fun f =>
    (offset (rebuild R f) : ZMod (3^(i+r))) = a)
  have hleft : E ⊆ hit.image (@rebuild R B) := by
    intro T hT
    obtain ⟨ht,he,ha⟩ := hE T hT
    obtain ⟨g,hg,hgT⟩ := recover ht (show lone box T = B from congrArg Prod.fst he)
      (show fixedPart box T = R from congrArg Prod.snd he)
    exact mem_image.mpr ⟨g,mem_filter.mpr ⟨hg,by rwa [hgT]⟩,hgT⟩
  have hright : (choices box H B).image (@rebuild R B) ⊆
      ((range H).powersetCard r).filter (fun T => profile box T = profile box S) := by
    intro T hT
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hT
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, (rebuild_card hR hg).trans hsum⟩,
      rebuild_profile rfl rfl hg⟩
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact hsub (mem_filter.mp h).1
    obtain ⟨b,_,rfl⟩ := mem_image.mp h
    exact (chosen hg b).1
  apply (Nat.mul_le_mul_left _ ((card_le_card hleft).trans card_image_le)).trans
  apply hs.trans
  exact (card_image_of_injOn (rebuild_inj hR)).ge.trans (card_le_card hright)


theorem atom_of_boxes {i H r : ℕ} (hr : 0 < r) (hri : 10^40*r ≤ i) (hiH : i ≤ H) :
    Atom i H r := by
  intro a
  obtain ⟨L,box,hLp,hL,hLH,hlower,hbox,hupper,hlen,hdiam⟩ := good_boxes hr hri hiH
  let U := (range H).powersetCard r
  let bad := U.filter (fun T => 4*(T.image box).card ≤ 3*r)
  let good := U.filter (fun T => 3*r < 4*(T.image box).card ∧
    (offset T : ZMod (3^(i+r))) = a)
  let hits := U.filter (fun T => (offset T : ZMod (3^(i+r))) = a)
  let D := U.image (profile box)
  have hbad : 100^r * bad.card ≤ H.choose r :=
    occupancy_bound H r L box hLH (by omega) hupper
  have htotal (E : Finset (Finset ℕ)) (hE : E ⊆ U) :
      E.card = ∑ d ∈ D, (E.filter fun T => profile box T = d).card := by
    have hm : ∀ T ∈ E, profile box T ∈ D := fun _ h => mem_image_of_mem _ (hE h)
    simpa using (sum_fiberwise_of_maps_to (g := profile box) hm (fun _ => (1:ℕ))).symm
  have hgood : 50^r * good.card ≤ U.card := by
    rw [htotal good (filter_subset _ _), htotal U (Finset.Subset.refl _), mul_sum]
    apply sum_le_sum
    intro d _
    by_cases h : (good.filter fun T => profile box T = d).Nonempty
    · obtain ⟨S,hS⟩ := h
      obtain ⟨hgoodS,rfl⟩ := mem_filter.mp hS
      obtain ⟨hs,hg,_⟩ := mem_filter.mp hgoodS
      apply profile_bound hr hri hiH hL hLp hlower hbox hupper hlen hdiam a hs hg
      intro T hT
      obtain ⟨hgoodT,he⟩ := mem_filter.mp hT
      obtain ⟨ht,_,ha⟩ := mem_filter.mp hgoodT
      exact ⟨(mem_powersetCard.mp ht).1,he,ha⟩
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty, mul_zero]
      exact Nat.zero_le _
  have hU : U.card = H.choose r := by
    unfold U
    rw [card_powersetCard, card_range]
  have hsub : hits ⊆ bad ∪ good := by
    intro T hT
    obtain ⟨ht,ha⟩ := mem_filter.mp hT
    apply mem_union.mpr
    by_cases h : 4 * (T.image box).card ≤ 3*r
    · exact Or.inl (mem_filter.mpr ⟨ht,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨ht, lt_of_not_ge h, ha⟩)
  have hp : 2 * 6^r ≤ 50^r := by
    calc
      _ ≤ 2^r * 6^r := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  have hb : 2 * (6^r * bad.card) ≤ H.choose r := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (hp.trans (Nat.pow_le_pow_left (by decide) r))).trans hbad
  have hg : 2 * (6^r * good.card) ≤ H.choose r := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ hp).trans (hgood.trans_eq hU)
  change 6^r * hits.card ≤ H.choose r
  apply (Nat.mul_le_mul_left _ ((card_le_card hsub).trans (card_union_le _ _))).trans
  rw [mul_add]
  omega

theorem atom_zero (i H : ℕ) : Atom i H 0 := by
  intro a
  rw [pow_zero, one_mul]
  exact (card_filter_le _ _).trans_eq (by rw [card_powersetCard, card_range])

end FourthUniform
end

end FourthUniformInternal
