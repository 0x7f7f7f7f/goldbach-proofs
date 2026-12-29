import Conjectures.TriangleLogSaving.Hd01.CubeLoss

-- CubeOrbit
section
open Finset
open scoped BigOperators

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Replacing the point by an average of translates leaves the outer mean fixed. -/
theorem orbit {t : ℕ} (ht : 0 < t) (b : ℕ) (F : ZMod P → ℝ) :
    (𝔼 x : ZMod P, F x) =
      𝔼 x : ZMod P, 𝔼 j ∈ range t, F (x + ((j*b:ℕ) : ZMod P)) := by
  rw [expect_comm]
  simp only [move, expect_const (nonempty_range_iff.mpr ht.ne')]

def aligned (t u v w : ℕ) (h k : ZMod P) :=
  four (atom t) (atom u) (atom v) (atom w) h k

theorem aligned_abs {t u v w : ℕ} (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (h k x : ZMod P) : |aligned t u v w h k x| ≤ 1 := by
  simpa only [one_pow, aligned, four] using
    (abs_prod4 (atom_abs ht x) (atom_abs hu (x+h)) (atom_abs hv (x+k))
      (atom_abs hw (x+h+k)))

theorem atom_stationary {y : ZMod P} {t b m u : ℕ}
    (hy : mark (t*b) y < 1) (hm : m < t) (hu : u ∣ b) :
    atom u (y + ((m*b : ℕ) : ZMod P)) = atom u y := by
  obtain ⟨h0,h1⟩ := mark_lt hy
  exact atom_keep h0 ((Nat.add_le_add le_rfl (Nat.mul_le_mul_right b hm.le)).trans_lt h1)
    (dvd_mul_of_dvd_right hu m)

/-- The first factor runs through a full period and the other three stay fixed. -/
theorem aligned_zero {t u v w b : ℕ} (ht : 0 < t) (htb : t.Coprime b)
    (hu : u ∣ b) (hv : v ∣ b) (hw : w ∣ b)
    {h k x : ZMod P} (hb : boundary (t*b) h k x < 1) :
    (𝔼 j ∈ range t, aligned t u v w h k (x + ((j*b : ℕ) : ZMod P))) = 0 := by
  obtain ⟨h0,h1,h2,h3⟩ := boundary_lt hb
  obtain ⟨hx,hy⟩ := mark_lt h0
  calc
    _ = 𝔼 j ∈ range t, atom t (x + ((j*b : ℕ) : ZMod P)) *
        atom u (x+h) * atom v (x+k) * atom w (x+h+k) := by
      apply expect_congr rfl
      intro j hj
      unfold aligned four
      rw [add_right_comm x ((j*b : ℕ) : ZMod P) h, add_right_comm x ((j*b : ℕ) : ZMod P) k, add_right_comm (x+h) ((j*b : ℕ) : ZMod P) k,
        atom_stationary h1 (mem_range.mp hj) hu, atom_stationary h2 (mem_range.mp hj) hv,
        atom_stationary h3 (mem_range.mp hj) hw]
    _ = 0 := by
      rw [← expect_mul, ← expect_mul, ← expect_mul, atom_period ht htb hx hy]
      simp

theorem aligned_mean {t u v w b : ℕ} (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (htb : t.Coprime b) (hub : u ∣ b) (hvb : v ∣ b) (hwb : w ∣ b)
    (h k x : ZMod P) :
    |𝔼 j ∈ range t, aligned t u v w h k (x + ((j*b : ℕ) : ZMod P))| ≤ boundary (t*b) h k x := by
  by_cases hb : boundary (t*b) h k x < 1
  · rw [aligned_zero ht htb hub hvb hwb hb, abs_zero]
    exact boundary_nonneg _ _ _ _
  · refine (abs_expect_le _ _).trans ?_
    apply expect_le (nonempty_range_iff.mpr ht.ne')
    intro j _
    exact (aligned_abs ht hu hv hw _ _ _).trans (le_of_not_gt hb)

end Cube
end HD01
end
end

-- CubeStable
section
open Finset
open scoped BigOperators

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Transfer the cancellation of a mean to a slowly varying real weight. -/
theorem stable {ι : Type} {s : Finset ι} (hs : s.Nonempty) (w f : ι → ℝ)
    {a Z L B : ℝ} (ha : |a| ≤ Z) (hw : ∀ j ∈ s, |w j - a| ≤ L)
    (hf : ∀ j ∈ s, |f j| ≤ 1) (hb : |𝔼 j ∈ s, f j| ≤ B) :
    |𝔼 j ∈ s, w j * f j| ≤ Z * B + L := by
  have h : (𝔼 j ∈ s, w j * f j) =
      a * (𝔼 j ∈ s, f j) + (𝔼 j ∈ s, (w j - a) * f j) := by
    rw [mul_expect, ← expect_add_distrib]
    apply expect_congr rfl
    intro j _
    ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  · refine (abs_expect_le _ _).trans (expect_le hs ?_)
    intro j hj
    rw [abs_mul]
    exact (mul_le_mul (hw j hj) (hf j hj) (abs_nonneg _)
      ((abs_nonneg _).trans (hw j hj))).trans_eq (mul_one L)

theorem aligned_weight {t u v w b : ℕ} (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hpos : 0 < b) (htb : t.Coprime b) (hub : u ∣ b) (hvb : v ∣ b) (hwb : w ∣ b)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) (h k : ZMod P) :
    |𝔼 x : ZMod P, face ρ h k x * aligned t u v w h k x| ≤
      408 * Z^5 * ((t*b : ℕ) : ℝ) / P := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  rw [orbit ht b]
  refine (abs_expect_le _ _).trans ?_
  calc
    _ ≤ 𝔼 x : ZMod P, (Z^4 * boundary (t*b) h k x + 400 * Z^5 * ((t*b : ℕ) : ℝ) / P) := by
      apply expect_le_expect
      intro x _
      refine stable (nonempty_range_iff.mpr ht.ne')
        (fun j => face ρ h k (x + ((j*b : ℕ) : ZMod P)))
        (fun j => aligned t u v w h k (x + ((j*b : ℕ) : ZMod P)))
        (face_abs hρ h k x) ?_ (fun j _ => aligned_abs ht hu hv hw _ _ _)
        (aligned_mean ht hu hv hw htb hub hvb hwb h k x)
      intro j hj
      refine (face_delta hρ hρ' h k x (j*b)).trans ?_
      have hm := Nat.mul_le_mul_right b (mem_range.mp hj).le
      gcongr
    _ ≤ 408 * Z^5 * ((t*b : ℕ) : ℝ) / P := by
      rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      have hb := expect_boundary (Nat.mul_pos ht hpos) h k
      have hz' : Z^4 ≤ Z^5 := pow_le_pow_right₀ hZ (by decide)
      calc
        _ ≤ Z^5 * (8 * ((t*b : ℕ) : ℝ) / P) + 400 * Z^5 * ((t*b : ℕ) : ℝ) / P := by
          exact add_le_add (mul_le_mul hz' hb (expect_nonneg fun _ _ =>
            boundary_nonneg _ _ _ _) (by positivity)) le_rfl
        _ = _ := by ring

/-- Each of the three other moduli only needs to be coprime to the first. -/
theorem weighted_good {Y d t u v w : ℕ} {D : Finset ℕ} (h : Family Y d D)
    (ht : t ∈ D) (hu : u ∈ good D t) (hv : v ∈ good D t) (hw : w ∈ good D t)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) (i j : ZMod P) :
    |𝔼 x : ZMod P, face ρ i j x * aligned t u v w i j x| ≤
      408 * Z^5 * (d:ℝ)^4 / P := by
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  have hb : 0 < u*v*w := Nat.mul_pos (Nat.mul_pos (h.pos hu) (h.pos hv)) (h.pos hw)
  have hc : t.Coprime (u*v*w) := (hu'.mul_right hv').mul_right hw'
  have he : t*(u*v*w) ≤ d^4 := calc
    _ ≤ d*(d*d*d) := Nat.mul_le_mul (h _ ht).2.1
      (Nat.mul_le_mul (Nat.mul_le_mul (h _ hu).2.1 (h _ hv).2.1) (h _ hw).2.1)
    _ = _ := by ring
  refine (aligned_weight (h.pos ht) (h.pos hu) (h.pos hv) (h.pos hw) hb hc
    (dvd_mul_of_dvd_left (dvd_mul_right u v) w)
    (dvd_mul_of_dvd_left (dvd_mul_left v u) w)
    (dvd_mul_left w (u*v)) hZ hρ hρ' i j).trans ?_
  have he' : ((t*(u*v*w):ℕ):ℝ) ≤ (d:ℝ)^4 := by exact_mod_cast he
  gcongr

end Cube
end HD01
end
end

-- CubeGood
section
open Finset
open scoped BigOperators

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Fix the divisor at the origin and sum over the other three positions. -/
def corr (ρ : ZMod P → ℝ) (t : ℕ) (S : Finset ℕ) (i j : ZMod P) :=
  𝔼 x : ZMod P, face ρ i j x * four (atom t) (combo S) (combo S) (combo S) i j x

theorem corr_expand (ρ : ZMod P → ℝ) (t : ℕ) (S : Finset ℕ) (i j : ZMod P) :
    corr ρ t S i j = ∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S,
      𝔼 x : ZMod P, face ρ i j x * aligned t u v w i j x := by
  unfold corr
  simp only [← expect_sum_comm]
  apply expect_congr rfl
  intro x _
  simp only [aligned, four, combo, ← sum_mul, ← mul_sum]

theorem sum3_abs (S : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) {a : ℝ}
    (hf : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, |f u v w| ≤ a) :
    |∑ u ∈ S, ∑ v ∈ S, ∑ w ∈ S, f u v w| ≤ (S.card:ℝ)^3 * a := by
  calc
    _ ≤ ∑ _ ∈ S, ∑ _ ∈ S, ∑ _ ∈ S, a := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro u hu
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro v hv
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hf u hu v hv))
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

theorem corr_good {Y d t : ℕ} {D : Finset ℕ} (h : Family Y d D) (ht : t ∈ D)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) (i j : ZMod P) :
    |corr ρ t (good D t) i j| ≤ 408 * Z^5 * (d:ℝ)^7 / P := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  have hc : ((good D t).card:ℝ) ≤ d := by
    exact_mod_cast (card_le_card (good_sub D t)).trans h.card_le
  rw [corr_expand]
  refine (sum3_abs _ _ (fun _ hu _ hv _ hw => weighted_good h ht hu hv hw hZ hρ hρ' i j)).trans ?_
  calc
    _ ≤ (d:ℝ)^3 * (408 * Z^5 * (d:ℝ)^4 / P) := by gcongr
    _ = _ := by ring

/-- Recover the four copies of the original sum from the fixed-origin pieces. -/
theorem face_sum (ρ : ZMod P → ℝ) (D : Finset ℕ) (i j : ZMod P) :
    (𝔼 x : ZMod P, face (fun y => ρ y * combo D y) i j x) =
      ∑ t ∈ D, corr ρ t D i j := by
  unfold corr
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro x _
  simp only [face, four, ← mul_sum, ← sum_mul, combo]
  ring

end Cube
end HD01
end
end

-- CubePair
section
open Finset
open scoped BigOperators

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Sum over the possible locations of a collision with the origin. -/
def shiftSum (g : ZMod P → ℝ) (i j x : ZMod P) := g (x+i) + g (x+j) + g (x+i+j)

theorem shift_expect (g : ZMod P → ℝ) (x : ZMod P) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, shiftSum g i j x) = 3 * (𝔼 y : ZMod P, g y) := by
  simp only [shiftSum, expect_add_distrib, Fintype.expect_const, move_left]
  ring

theorem swap_three (F : ZMod P → ZMod P → ZMod P → ℝ) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, 𝔼 x : ZMod P, F i j x) =
      𝔼 x : ZMod P, 𝔼 i : ZMod P, 𝔼 j : ZMod P, F i j x := by
  conv_rhs => rw [expect_comm]
  apply expect_congr rfl
  intro i _
  exact expect_comm _ _ _

theorem pair_expect (f g : ZMod P → ℝ) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, 𝔼 x : ZMod P, f x * shiftSum g i j x) =
      (𝔼 x : ZMod P, f x) * (3 * (𝔼 y : ZMod P, g y)) := by
  rw [swap_three]
  simp only [← mul_expect, shift_expect]
  rw [expect_mul]

def err (D : Finset ℕ) (t : ℕ) (i j : ZMod P) : ℝ :=
  𝔼 x : ZMod P, |atom t x| * shiftSum (fun y => |combo (bad D t) y|) i j x

theorem err_expect {Y d t : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hd : 1 ≤ d)
    (h : Family Y d D) (ht : t ∈ D) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, err D t i j) ≤
      (48 / (Y:ℝ)^52) * (t:ℝ)⁻¹ := by
  have ht' := expect_atom_abs (P := P) (h.pos ht)
  have he := expect_combo_abs (P := P) (S := bad D t)
    (fun _ hu => h.pos (mem_filter.mp hu).1)
  have hg := he.trans (mul_le_mul_of_nonneg_left (bad_mass hY hd h ht)
    (show (0:ℝ) ≤ 2 by norm_num))
  unfold err
  rw [pair_expect]
  have h0 : 0 ≤ 𝔼 y : ZMod P, |combo (bad D t) y| := expect_nonneg fun _ _ => abs_nonneg _
  calc
    _ ≤ (2 * (t:ℝ)⁻¹) * (3 * (2 * (4 / (Y:ℝ)^52))) := by
      exact mul_le_mul ht' (mul_le_mul_of_nonneg_left hg (by norm_num))
        (by positivity) (by positivity)
    _ = _ := by ring

end Cube
end HD01
end
end

-- CubeCompare
section
open Finset
open scoped BigOperators

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Removing the factors not coprime to the origin only costs their first moments. -/
theorem rest_delta {Y d : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1) (t : ℕ) (i j x : ZMod P) :
    |combo D (x+i) * combo D (x+j) * combo D (x+i+j) -
        combo (good D t) (x+i) * combo (good D t) (x+j) * combo (good D t) (x+i+j)| ≤
      1601^2 * shiftSum (fun y => |combo (bad D t) y|) i j x := by
  have he (y : ZMod P) : combo D y - combo (good D t) y = combo (bad D t) y := by
    rw [combo_split D t y, add_sub_cancel_left]
  have hA := combo_abs hY hP h hm (Subset.refl D)
  have hB := combo_abs hY hP h hm (good_sub D t)
  simpa only [he, shiftSum] using
    (delta3 (d := combo (good D t) (x+i)) (c := combo D (x+i+j))
      (hA (x+i)) (hA (x+j)) (hB (x+j)) (hB (x+i+j)))

theorem delta_face {Y d : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1) (t : ℕ)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hρ : ∀ x, |ρ x| ≤ Z) (i j x : ZMod P) :
    |face ρ i j x * four (atom t) (combo D) (combo D) (combo D) i j x -
      face ρ i j x * four (atom t) (combo (good D t)) (combo (good D t))
        (combo (good D t)) i j x| ≤
      Z^4 * 1601^2 * (|atom t x| * shiftSum (fun y => |combo (bad D t) y|) i j x) := by
  have h1 := rest_delta hY hP h hm t i j x
  have h2 := face_abs hρ i j x
  unfold four
  rw [← mul_sub, mul_assoc (atom t x), mul_assoc (atom t x), mul_assoc (atom t x),
    mul_assoc (atom t x), ← mul_sub, abs_mul, abs_mul (atom t x)]
  refine (mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (abs_nonneg (atom t x)))
    (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

theorem corr_delta {Y d : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1) (t : ℕ)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hρ : ∀ x, |ρ x| ≤ Z) (i j : ZMod P) :
    |corr ρ t D i j - corr ρ t (good D t) i j| ≤ Z^4 * 1601^2 * err D t i j := by
  unfold corr err
  rw [← expect_sub_distrib, mul_expect]
  refine (abs_expect_le _ _).trans (expect_le_expect ?_)
  exact fun x _ => delta_face hY hP h hm t hρ i j x

theorem corr_all {Y d t : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (h : Family Y d D) (ht : t ∈ D) (hm : mass D ≤ 1)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) (i j : ZMod P) :
    |corr ρ t D i j| ≤ 408 * Z^5 * (d:ℝ)^7 / P + Z^4 * 1601^2 * err D t i j := by
  have he := corr_delta hY hP h hm t hρ i j
  have hg := corr_good h ht hZ hρ hρ' i j
  rw [show corr ρ t D i j = corr ρ t (good D t) i j +
      (corr ρ t D i j - corr ρ t (good D t) i j) by ring]
  exact (abs_add_le _ _).trans (add_le_add hg he)

end Cube
end HD01
end
end

-- CubeAggregate
section
open Finset
open scoped BigOperators

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

theorem corr_mean {Y d t : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hd : 1 ≤ d) (hP : P ≤ Y^2010)
    (h : Family Y d D) (ht : t ∈ D) (hm : mass D ≤ 1)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, |corr ρ t D i j|) ≤
      408 * Z^5 * (d:ℝ)^7 / P + Z^4 * 1601^2 * (48 / (Y:ℝ)^52 * (t:ℝ)⁻¹) := by
  calc
    _ ≤ 𝔼 i : ZMod P, 𝔼 j : ZMod P,
        (408 * Z^5 * (d:ℝ)^7 / P + Z^4 * 1601^2 * err D t i j) := by
      apply expect_le_expect
      intro i _
      exact expect_le_expect fun j _ => corr_all hY hP h ht hm hZ hρ hρ' i j
    _ ≤ _ := by
      simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect]
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (err_expect hY hd h ht) (by positivity))

theorem aggregate {Y d : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hd : 1 ≤ d) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) :
    (𝔼 i : ZMod P, 𝔼 j : ZMod P, |𝔼 x : ZMod P, face (fun y => ρ y * combo D y) i j x|) ≤
      408 * Z^5 * (d:ℝ)^8 / P + Z^4 * 1601^2 * (48 / (Y:ℝ)^52) := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  have hc : (D.card:ℝ) ≤ d := by exact_mod_cast h.card_le
  calc
    _ ≤ 𝔼 i : ZMod P, 𝔼 j : ZMod P, ∑ t ∈ D, |corr ρ t D i j| := by
      apply expect_le_expect
      intro i _
      apply expect_le_expect
      intro j _
      rw [face_sum]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ D, 𝔼 i : ZMod P, 𝔼 j : ZMod P, |corr ρ t D i j| := by
      simp only [expect_sum_comm]
    _ ≤ ∑ t ∈ D, (408 * Z^5 * (d:ℝ)^7 / P + Z^4 * 1601^2 * (48 / (Y:ℝ)^52 * (t:ℝ)⁻¹)) :=
      sum_le_sum fun t ht => corr_mean hY hd hP h ht hm hZ hρ hρ'
    _ = (D.card:ℝ) * (408 * Z^5 * (d:ℝ)^7 / P) +
        Z^4 * 1601^2 * (48 / (Y:ℝ)^52 * mass D) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
      rfl
    _ ≤ (d:ℝ) * (408 * Z^5 * (d:ℝ)^7 / P) +
        Z^4 * 1601^2 * (48 / (Y:ℝ)^52 * 1) := by gcongr
    _ = _ := by ring

end Cube
end HD01
end
end

-- CubeNorm
section
open Finset
open scoped BigOperators

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- A bounded function costs just four powers of its supremum
when replacing the square of a face mean by its absolute first moment. -/
theorem cube_le {F : ZMod P → ℝ} {B : ℝ} (hF : ∀ x, |F x| ≤ B) :
    cube F ≤ B^4 * (𝔼 i : ZMod P, 𝔼 j : ZMod P, |𝔼 x : ZMod P, face F i j x|) := by
  unfold cube
  rw [mul_expect]
  apply expect_le_expect
  intro i _
  rw [mul_expect]
  apply expect_le_expect
  intro j _
  have he : |𝔼 x : ZMod P, face F i j x| ≤ B^4 :=
    (abs_expect_le _ _).trans (expect_le univ_nonempty fun x _ => face_abs hF i j x)
  change (𝔼 x : ZMod P, face F i j x)^2 ≤ _
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

theorem cube_scale (F : ZMod P → ℝ) (a : ℝ) :
    cube (fun x => F x * a) = cube F * a^8 := by
  unfold cube
  rw [expect_mul]
  apply expect_congr rfl
  intro i _
  rw [expect_mul]
  apply expect_congr rfl
  intro j _
  have he : (𝔼 x : ZMod P,
      F x * a * (F (x+i) * a) * (F (x+j) * a) * (F (x+i+j) * a)) =
      (𝔼 x : ZMod P, F x * F (x+i) * F (x+j) * F (x+i+j)) * a^4 := by
    rw [expect_mul]
    apply expect_congr rfl
    intro x _
    ring
  rw [he]
  ring

theorem simplify_bound (Z A B : ℝ) (hZ : 1 ≤ Z) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (Z*1601)^4 * (408 * Z^5 * A + Z^4 * 1601^2 * (48 * B)) ≤
      (10:ℝ)^30 * Z^9 * (A + B) := by
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  have hz' : Z^8 ≤ Z^9 := pow_le_pow_right₀ hZ (by decide)
  calc
    _ = (408 * 1601^4) * Z^9 * A + (48 * 1601^6) * Z^8 * B := by ring
    _ ≤ (10:ℝ)^30 * Z^9 * A + (10:ℝ)^30 * Z^9 * B := by gcongr <;> norm_num
    _ = _ := by ring

theorem raw_bound {Y d : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hd : 1 ≤ d) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1)
    {Z : ℝ} {ρ : ZMod P → ℝ} (hZ : 1 ≤ Z) (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) :
    cube (fun x => ρ x * combo D x) ≤
      (10:ℝ)^30 * Z^9 * ((d:ℝ)^8/P + 1/(Y:ℝ)^52) := by
  have hF (x : ZMod P) : |ρ x * combo D x| ≤ Z * 1601 := by
    rw [abs_mul]
    exact mul_le_mul (hρ x) (combo_abs hY hP h hm (Subset.refl D) x) (abs_nonneg _)
      (zero_le_one.trans hZ)
  refine (cube_le hF).trans ?_
  refine (mul_le_mul_of_nonneg_left (aggregate hY hd hP h hm hZ hρ hρ') (by positivity)).trans ?_
  rw [mul_div_assoc, show 48 / (Y:ℝ)^52 = 48 * (1 / (Y:ℝ)^52) by ring]
  exact simplify_bound _ _ _ hZ (by positivity) (by positivity)

end Cube

/-- Weighted eight-point estimate for the normalised divisor majorant. -/
theorem cube_nu (Y d : ℕ) (D : Finset ℕ) {P : ℕ} [Fact P.Prime] (Z : ℝ)
    (ρ : ZMod P → ℝ) (hY : 2 ≤ Y) (hd : 1 ≤ d) (hP : P ≤ Y^2010)
    (hD : Cube.Family Y d D)
    (hm : 0 < mass D) (hm' : mass D ≤ 1) (hZ : 1 ≤ Z)
    (hρ : ∀ x, |ρ x| ≤ Z) (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P) :
    cube (fun x => ρ x * (nu D x - 1)) ≤
      (10:ℝ)^30 * Z^9 * (mass D)⁻¹^8 * ((d:ℝ)^8/P + 1/(Y:ℝ)^52) := by
  have he : (fun x => ρ x * (nu D x - 1)) =
      (fun x => ρ x * Cube.combo D x * (mass D)⁻¹) := by
    funext x
    rw [nu, Cube.combo_eq]
    field_simp
  rw [he, Cube.cube_scale]
  refine (mul_le_mul_of_nonneg_right
    (Cube.raw_bound hY hd hP hD hm' hZ hρ hρ')
    (show 0 ≤ (mass D)⁻¹^8 by positivity)).trans ?_
  exact le_of_eq (by ring)

end HD01
end
end
