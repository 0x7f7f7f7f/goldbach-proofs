import Conjectures.TriangleLogSaving.Hd01.Factors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

-- CubeSmall
section
open Finset

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Every short factor is itself a prime above the cutoff. -/
def Family (Y d : ℕ) (D : Finset ℕ) : Prop :=
  ∀ t ∈ D, d < 2*t ∧ t ≤ d ∧ t.Prime ∧ Y^52 < t

theorem Family.pos {Y d t : ℕ} {D : Finset ℕ} (h : Family Y d D)
    (ht : t ∈ D) : 0 < t := by
  have := (h t ht).1
  omega

theorem Family.card_le {Y d : ℕ} {D : Finset ℕ} (h : Family Y d D) : D.card ≤ d := by
  have hi : D ⊆ Icc 1 d := fun t ht => mem_Icc.mpr ⟨h.pos ht, (h t ht).2.1⟩
  simpa [Nat.card_Icc] using card_le_card hi

/-- A representative of this size has fewer than forty primes above the cutoff. -/
theorem large_count {Y m k : ℕ} (hk : k ≤ 2010) (hY : 2 ≤ Y) (hm : 0 < m) (h : m ≤ Y^k) :
    (m.primeFactors.filter (fun p => Y^52 < p)).card ≤ 40 := by
  let A := m.primeFactors.filter fun p => Y^52 < p
  have ha : A ⊆ m.primeFactors := filter_subset _ _
  have he : Y^(52 * A.card) ≤ m := calc
    Y^(52 * A.card) = ∏ _p ∈ A, Y^52 := by rw [prod_const, pow_mul]
    _ ≤ ∏ p ∈ A, p := prod_le_prod fun _ hp => (mem_filter.mp hp).2.le
    _ ≤ m := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset A m.primeFactors id ha).trans
      (Nat.prod_primeFactors_dvd m))
  change A.card ≤ 40
  by_contra! hc
  have hlt := Nat.pow_lt_pow_right (show 1 < Y by omega) (show k < 52 * A.card by omega)
  have hb : Y^(52 * A.card) ≤ Y^k := Nat.le_trans he h
  exact Nat.not_lt_of_ge hb hlt

theorem mults_le {Y d : ℕ} {D : Finset ℕ}
    (hY : 2 ≤ Y) (hP : P ≤ Y^2010) (h : Family Y d D) (x : ZMod P) :
    mults D x ≤ 1600 := by
  by_cases he : x.val = 0
  · simp [mults, he]
  let A := x.val.primeFactors.filter fun p => Y^52 < p
  have ha : A.card ≤ 40 := large_count (k := 2010) le_rfl hY (Nat.pos_of_ne_zero he) (x.val_lt.le.trans hP)
  let B := D.filter fun t => x.val ≠ 0 ∧ t ∣ x.val
  have hi : B ⊆ A := by
    intro t ht
    obtain ⟨htD, _, htX⟩ := mem_filter.mp ht
    obtain ⟨_, _, hp, hlo⟩ := h t htD
    exact mem_filter.mpr ⟨hp.mem_primeFactors htX he, hlo⟩
  have hb : B.card ≤ 1600 := (card_le_card hi).trans (ha.trans (by decide))
  have heq : mults D x = B.card := by simp [mults, B]
  rw [heq]
  exact_mod_cast hb

end Cube

theorem nu_le (Y d : ℕ) (D : Finset ℕ) {P : ℕ} [Fact P.Prime]
    (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (hD : Cube.Family Y d D)
    (hm : 0 < mass D) (x : ZMod P) : nu D x ≤ 1600 * (mass D)⁻¹ := by
  rw [nu, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Cube.mults_le hY hP hD x) (by positivity)

end HD01
end
end

-- CubeWeight
section
open Finset

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]


def good (D : Finset ℕ) (t : ℕ) : Finset ℕ := D.filter fun u => t.Coprime u

def bad (D : Finset ℕ) (t : ℕ) : Finset ℕ := D.filter fun u => ¬ t.Coprime u

theorem good_sub (D : Finset ℕ) (t : ℕ) : good D t ⊆ D := filter_subset _ _

/-- Count distinct positive multiples in a bounded set. -/
theorem multiples_le {S : Finset ℕ} {d t : ℕ} (ht : 0 < t)
    (h : ∀ m ∈ S, 0 < m ∧ m ≤ d ∧ t ∣ m) : S.card ≤ d / t := by
  have hs : S ⊆ (Icc 1 (d/t)).image (fun j => t*j) := by
    intro m hm
    obtain ⟨h1, h2, j, rfl⟩ := h m hm
    have hj : j ≠ 0 := by intro he; simp [he] at h1
    exact mem_image.mpr ⟨j, mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj,
      (Nat.le_div_iff_mul_le ht).mpr (by rwa [Nat.mul_comm])⟩, rfl⟩
  have hc : S.card ≤ (Icc 1 (d/t)).card := (card_le_card hs).trans card_image_le
  simpa [Nat.card_Icc] using hc

theorem bad_card {Y d t : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (h : Family Y d D)
    (ht : t ∈ D) : (bad D t).card ≤ 2 * (d / Y^52) := by
  have hp : 0 < Y^52 := Nat.pow_pos (by omega)
  obtain ⟨_, _, hpt, ht'⟩ := h t ht
  have hc : (bad D t).card ≤ d / t := by
    refine multiples_le hpt.pos ?_
    intro u hu
    obtain ⟨hu', hn⟩ := mem_filter.mp hu
    exact ⟨h.pos hu', (h u hu').2.1, by
      by_contra hdiv
      exact hn (hpt.coprime_iff_not_dvd.mpr hdiv)⟩
  exact (hc.trans (Nat.div_le_div_left ht'.le hp)).trans
    (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)

/-- The dyadic range gives a uniform bound on the mass of excluded terms. -/
theorem bad_mass {Y d t : ℕ} {D : Finset ℕ} (hY : 2 ≤ Y) (hd : 1 ≤ d)
    (h : Family Y d D) (ht : t ∈ D) : mass (bad D t) ≤ 4 / (Y:ℝ)^52 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hy : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hc : ((bad D t).card : ℝ) * (Y:ℝ)^52 ≤ 2 * (d:ℝ) := by
    have hh : (bad D t).card * Y^52 ≤ 2*d := calc
      _ ≤ 2 * (d / Y^52) * Y^52 := Nat.mul_le_mul_right _ (bad_card hY h ht)
      _ ≤ 2*d := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    exact_mod_cast hh
  calc
    mass (bad D t) ≤ ∑ _u ∈ bad D t, 2 / (d:ℝ) := by
      apply sum_le_sum
      intro u hu
      have huD := (mem_filter.mp hu).1
      have hu' : 0 < (u:ℝ) := by exact_mod_cast (h.pos huD)
      rw [← one_div, div_le_div_iff₀ hu' hd', one_mul]
      exact_mod_cast (h u huD).1.le
    _ = ((bad D t).card : ℝ) * (2 / (d:ℝ)) := by simp
    _ ≤ 4 / (Y:ℝ)^52 := by
      rw [← mul_div_assoc, div_le_div_iff₀ hd' (by positivity)]
      linarith

end Cube
end HD01
end
end

-- CubeAtoms
section
open Finset
open scoped BigOperators

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- The excluded representative zero must be omitted even at a wrap. -/
def hit (t : ℕ) (x : ZMod P) : ℝ := if x.val ≠ 0 ∧ t ∣ x.val then 1 else 0

def atom (t : ℕ) (x : ZMod P) : ℝ := hit t x - (t:ℝ)⁻¹

def combo (D : Finset ℕ) (x : ZMod P) : ℝ := ∑ t ∈ D, atom t x

omit [Fact P.Prime] in
theorem combo_eq (D : Finset ℕ) (x : ZMod P) : combo D x = mults D x - mass D := by
  simp only [combo, atom, hit, sum_sub_distrib, mults, mass]

omit [Fact P.Prime] in
theorem combo_split (D : Finset ℕ) (t : ℕ) (x : ZMod P) :
    combo D x = combo (good D t) x + combo (bad D t) x := by
  exact (sum_filter_add_sum_filter_not D (fun u => t.Coprime u) (fun u => atom u x)).symm

theorem combo_abs {Y d : ℕ} {D S : Finset ℕ} (hY : 2 ≤ Y) (hP : P ≤ Y^2010)
    (h : Family Y d D) (hm : mass D ≤ 1) (hs : S ⊆ D) (x : ZMod P) :
    |combo S x| ≤ 1601 := by
  have h' : Family Y d S := fun t ht => h t (hs ht)
  have h1 : 0 ≤ mass S := sum_nonneg fun _ _ => by positivity
  have h2 : mass S ≤ 1 := le_trans (show mass S ≤ mass D from
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)) hm
  have h3 : 0 ≤ mults S x := sum_nonneg fun _ _ => by split <;> simp
  have h4 := mults_le hY hP h' x
  rw [combo_eq, abs_le]
  constructor <;> linarith only [h1,h2,h3,h4]

omit [Fact P.Prime] in
theorem atom_abs {t : ℕ} (ht : 0 < t) (x : ZMod P) : |atom t x| ≤ 1 := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t from ht)
  have h1 : (t:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht'
  have h2 : 0 ≤ (t:ℝ)⁻¹ := by positivity
  rw [atom, hit, abs_le]
  split <;> constructor <;> linarith

/-- A positive multiple is counted at most once among the representatives. -/
theorem expect_hit {t : ℕ} (ht : 0 < t) :
    (𝔼 x : ZMod P, hit t x) ≤ (t:ℝ)⁻¹ := by
  let S := univ.filter (fun x : ZMod P => x.val ≠ 0 ∧ t ∣ x.val)
  have hS : S.card ≤ P / t := by
    rw [← card_image_of_injective S (ZMod.val_injective P)]
    apply multiples_le ht
    intro m hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    obtain ⟨_,hx0,hd⟩ := mem_filter.mp hx
    exact ⟨Nat.pos_of_ne_zero hx0,x.val_lt.le,hd⟩
  have eq : (∑ x : ZMod P, hit t x) = (S.card:ℝ) := by simp [hit, S]
  have hp : 0 < (P:ℝ) := by exact_mod_cast (Fact.out : P.Prime).pos
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, eq, ← one_div, div_le_div_iff₀ hp ht', one_mul]
  exact_mod_cast (Nat.le_div_iff_mul_le ht).mp hS

theorem expect_atom_abs {t : ℕ} (ht : 0 < t) :
    (𝔼 x : ZMod P, |atom t x|) ≤ 2 * (t:ℝ)⁻¹ := by
  calc
    _ ≤ 𝔼 x : ZMod P, (hit t x + (t:ℝ)⁻¹) := by
      apply expect_le_expect
      intro x _
      have h : 0 ≤ hit t x := by unfold hit; split <;> simp
      have h' : 0 ≤ (t:ℝ)⁻¹ := by positivity
      rw [atom, abs_le]
      constructor <;> linarith
    _ ≤ 2 * (t:ℝ)⁻¹ := by
      rw [expect_add_distrib, Fintype.expect_const, two_mul]
      exact add_le_add_left (expect_hit ht) _

theorem expect_combo_abs {S : Finset ℕ} (hS : ∀ t ∈ S, 0 < t) :
    (𝔼 x : ZMod P, |combo S x|) ≤ 2 * mass S := by
  calc
    _ ≤ 𝔼 x : ZMod P, ∑ t ∈ S, |atom t x| := by
      apply expect_le_expect
      intro x _
      exact abs_sum_le_sum_abs _ _
    _ ≤ 2 * mass S := by
      rw [expect_sum_comm, mass, mul_sum]
      exact sum_le_sum fun t ht => expect_atom_abs (hS t ht)

end Cube
end HD01
end
end

-- CubeStep
section
open Finset
open scoped BigOperators

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Coprimality makes the progression a permutation of the residues. -/
theorem period {t b : ℕ} (ht : 0 < t) (hb : t.Coprime b) (a : ℕ) :
    (𝔼 j ∈ range t, ((if t ∣ a + j*b then (1:ℝ) else 0) - (t:ℝ)⁻¹)) = 0 := by
  let v := fun j : ℕ => (a+j*b) % t
  have inj : Set.InjOn v (range t : Set ℕ) := by
    intro i hi j hj hij
    have hm : Nat.ModEq t (a+i*b) (a+j*b) := hij
    have h := Nat.ModEq.cancel_right_of_coprime hb (Nat.ModEq.add_left_cancel' a hm)
    exact (Nat.mod_eq_of_lt (mem_range.mp hi)).symm.trans
      ((show i % t = j % t from h).trans (Nat.mod_eq_of_lt (mem_range.mp hj)))
  have he : (range t).image v = range t := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ ht)
    · rw [card_image_iff.mpr inj]
  have hs : (∑ j ∈ range t, if t ∣ a+j*b then (1:ℝ) else 0) = 1 := calc
    _ = ∑ j ∈ range t, if v j = 0 then (1:ℝ) else 0 := by
      simp only [v, Nat.dvd_iff_mod_eq_zero]
    _ = ∑ r ∈ (range t).image v, if r = 0 then (1:ℝ) else 0 :=
      (sum_image (f := fun r => if r = 0 then (1:ℝ) else 0) inj).symm
    _ = 1 := by rw [he]; simp [ht]
  rw [expect_sub_distrib, expect_const (nonempty_range_iff.mpr ht.ne'),
    expect_eq_sum_div_card, hs, card_range, one_div, sub_self]

/-- Far from the wrap, the positive representative is translated in the integers. -/
theorem atom_move {x : ZMod P} {m : ℕ} (hx : x.val ≠ 0) (h : x.val + m < P) (t : ℕ) :
    atom t (x + (m : ZMod P)) =
      (if t ∣ x.val + m then (1:ℝ) else 0) - (t:ℝ)⁻¹ := by
  have he : (m : ZMod P).val = m := ZMod.val_natCast_of_lt (by omega)
  have hv : (x + (m : ZMod P)).val = x.val + m :=
    (ZMod.val_add_of_lt (by rwa [he] : x.val + (m : ZMod P).val < P)).trans (by rw [he])
  have hn : x.val + m ≠ 0 := by omega
  simp only [atom, hit, hv, hn, ne_eq, not_false_eq_true, true_and]

theorem atom_keep {x : ZMod P} {m t : ℕ} (hx : x.val ≠ 0) (h : x.val + m < P)
    (hd : t ∣ m) : atom t (x + (m : ZMod P)) = atom t x := by
  rw [atom_move hx h]
  simp [atom, hit, hx, Nat.dvd_add_left hd]

theorem atom_period {x : ZMod P} {t b : ℕ} (ht : 0 < t) (hb : t.Coprime b)
    (hx : x.val ≠ 0) (h : x.val + t*b < P) :
    (𝔼 j ∈ range t, atom t (x + ((j*b : ℕ) : ZMod P))) = 0 := by
  refine Eq.trans ?_ (period ht hb x.val)
  apply expect_congr rfl
  intro j hj
  exact atom_move hx (Nat.lt_of_le_of_lt
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_right b (mem_range.mp hj).le)) h) t

end Cube
end HD01
end
end

-- CubeBorder
section
open Finset
open scoped BigOperators

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Uniform averages are unchanged by translation. -/
theorem move (F : ZMod P → ℝ) (a : ZMod P) :
    (𝔼 x : ZMod P, F (x + a)) = 𝔼 x : ZMod P, F x :=
  Fintype.expect_equiv (Equiv.addRight a) (fun x => F (x+a)) F fun _ => rfl

theorem move_left (F : ZMod P → ℝ) (a : ZMod P) :
    (𝔼 x : ZMod P, F (a + x)) = 𝔼 x : ZMod P, F x :=
  Fintype.expect_equiv (Equiv.addLeft a) (fun x => F (a+x)) F fun _ => rfl

def mark (u : ℕ) (x : ZMod P) : ℝ := if x.val = 0 ∨ P ≤ x.val + u then 1 else 0

def boundary (u : ℕ) (h k x : ZMod P) : ℝ :=
  mark u x + mark u (x+h) + mark u (x+k) + mark u (x+h+k)

omit [Fact P.Prime] in
theorem mark_nonneg (u : ℕ) (x : ZMod P) : 0 ≤ mark u x := by
  unfold mark
  split <;> simp

theorem boundary_nonneg (u : ℕ) (h k x : ZMod P) : 0 ≤ boundary u h k x := by
  exact add_nonneg (add_nonneg (add_nonneg (mark_nonneg _ _) (mark_nonneg _ _))
    (mark_nonneg _ _)) (mark_nonneg _ _)

omit [Fact P.Prime] in
theorem mark_lt {u : ℕ} {x : ZMod P} (h : mark u x < 1) :
    x.val ≠ 0 ∧ x.val + u < P := by
  unfold mark at h
  split at h
  · exact False.elim (lt_irrefl _ h)
  · omega

theorem boundary_lt {u : ℕ} {h k x : ZMod P} (hb : boundary u h k x < 1) :
    mark u x < 1 ∧ mark u (x+h) < 1 ∧ mark u (x+k) < 1 ∧ mark u (x+h+k) < 1 := by
  unfold boundary at hb
  have h0 := mark_nonneg u x
  have h1 := mark_nonneg u (x+h)
  have h2 := mark_nonneg u (x+k)
  have h3 := mark_nonneg u (x+h+k)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem expect_mark (u : ℕ) : (𝔼 x : ZMod P, mark u x) ≤ (u+1:ℝ) / P := by
  let S := univ.filter (fun x : ZMod P => x.val = 0 ∨ P ≤ x.val + u)
  have hs : S.image ZMod.val ⊆ insert 0 (Ico (P-u) P) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    rcases (mem_filter.mp hx).2 with he | he
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_Ico.mpr ⟨by omega,x.val_lt⟩))
  have hc : S.card ≤ u + 1 := by
    rw [← card_image_of_injective S (ZMod.val_injective P)]
    refine (card_le_card hs).trans ((card_insert_le _ _).trans ?_)
    rw [Nat.card_Ico]
    omega
  have he : (∑ x : ZMod P, mark u x) = (S.card:ℝ) := by simp [mark, S]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, he]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem expect_boundary {u : ℕ} (hu : 0 < u) (h k : ZMod P) :
    (𝔼 x : ZMod P, boundary u h k x) ≤ (8:ℝ) * u / P := by
  simp only [boundary, add_assoc, expect_add_distrib, move]
  have hh : (u+1:ℝ) ≤ 2 * (u:ℝ) := by exact_mod_cast (show u+1 ≤ 2*u by omega)
  have ha := (expect_mark (P := P) u).trans
    (div_le_div_of_nonneg_right hh (show 0 ≤ (P:ℝ) by positivity))
  rw [div_eq_mul_inv] at ha ⊢
  linarith only [ha]

end Cube
end HD01
end
end

-- CubeFace
section
open Finset
open scoped BigOperators

noncomputable section
namespace HD01
namespace Cube

variable {P : ℕ} [Fact P.Prime]

/-- Four factors at the corners of a parallelogram. -/
def four (f g l m : ZMod P → ℝ) (h k x : ZMod P) :=
  f x * g (x+h) * l (x+k) * m (x+h+k)

def face (f : ZMod P → ℝ) (h k : ZMod P) := four f f f f h k

theorem abs_prod4 {a b c d Z : ℝ} (ha : |a| ≤ Z) (hb : |b| ≤ Z)
    (hc : |c| ≤ Z) (hd : |d| ≤ Z) : |a*b*c*d| ≤ Z^4 := by
  have hz := (abs_nonneg _).trans ha
  simp only [abs_mul]
  calc
    _ ≤ Z*Z*Z*Z := by gcongr
    _ = Z^4 := by ring

theorem face_abs {Z : ℝ} {ρ : ZMod P → ℝ} (hρ : ∀ x, |ρ x| ≤ Z) (h k x : ZMod P) :
    |face ρ h k x| ≤ Z^4 := abs_prod4 (hρ _) (hρ _) (hρ _) (hρ _)

theorem delta3 {a b c d e f Z : ℝ} (ha : |a| ≤ Z) (hb : |b| ≤ Z)
    (he : |e| ≤ Z) (hf : |f| ≤ Z) :
    |a*b*c - d*e*f| ≤ Z^2 * (|a-d| + |b-e| + |c-f|) := by
  have hz := (abs_nonneg _).trans ha
  rw [show a*b*c - d*e*f = (a-d)*e*f + a*(b-e)*f + a*b*(c-f) by ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  simp only [abs_mul]
  calc
    _ ≤ |a-d| *Z*Z + Z*|b-e| *Z + Z*Z*|c-f| := by gcongr
    _ = _ := by ring

theorem delta4 {a b c d e f g j Z L : ℝ} (ha : |a| ≤ Z) (hb : |b| ≤ Z)
    (hc : |c| ≤ Z) (hf : |f| ≤ Z) (hg : |g| ≤ Z) (hj : |j| ≤ Z)
    (h1 : |a-e| ≤ L) (h2 : |b-f| ≤ L) (h3 : |c-g| ≤ L) (h4 : |d-j| ≤ L) :
    |a*b*c*d - e*f*g*j| ≤ 4 * Z^3 * L := by
  have hz := (abs_nonneg _).trans ha
  have hL := (abs_nonneg _).trans h1
  rw [show a*b*c*d - e*f*g*j = (a*b*c-e*f*g)*j + a*b*c*(d-j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (a*b*c)]
  have ht : |a*b*c - e*f*g| ≤ Z^2 * (L+L+L) :=
    (delta3 ha hb hf hg).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add h1 h2) h3) (sq_nonneg _))
  rw [abs_mul (a*b), abs_mul a]
  calc
    _ ≤ Z^2*(L+L+L)*Z + Z*Z*Z*L := by gcongr
    _ = _ := by ring

theorem walk_delta {ρ : ZMod P → ℝ} {L : ℝ} (hρ : ∀ x, |ρ (x+1) - ρ x| ≤ L)
    (x : ZMod P) (m : ℕ) : |ρ (x + (m:ZMod P)) - ρ x| ≤ (m:ℝ) * L := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Nat.cast_succ, add_mul, one_mul, add_comm (_*L)]
    exact (abs_sub_le _ (ρ (x + (m:ZMod P))) _).trans (add_le_add (hρ _) ih)

theorem face_delta {Z : ℝ} {ρ : ZMod P → ℝ} (hρ : ∀ x, |ρ x| ≤ Z)
    (hρ' : ∀ x, |ρ (x+1)-ρ x| ≤ 100*Z^2/P)
    (h k x : ZMod P) (m : ℕ) :
    |face ρ h k (x + (m:ZMod P)) - face ρ h k x| ≤
      400 * Z^5 * (m:ℝ) / P := by
  unfold face four
  rw [add_right_comm x (m:ZMod P) h, add_right_comm x (m:ZMod P) k, add_right_comm (x+h) (m:ZMod P) k]
  refine (delta4 (hρ _) (hρ _) (hρ _) (hρ _) (hρ _) (hρ _)
    (walk_delta hρ' _ m) (walk_delta hρ' _ m) (walk_delta hρ' _ m) (walk_delta hρ' _ m)).trans ?_
  exact le_of_eq (by ring)

end Cube
end HD01
end
end
