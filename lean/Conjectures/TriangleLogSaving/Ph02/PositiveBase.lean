import Conjectures.TriangleLogSaving.Ph02.Base

/- Each entry of the two integral vectors is biased by 2^21 and stored
   in 22 bits. The sparse rows only require adding the listed coordinates. -/
namespace PH2.Plus
open F Finset PBGuard

structure Cert where
  d : ℕ
  u : ℕ
  dt : ℕ
  ut : ℕ

def digit (z x : ℕ) : ℕ := (z >>> (22 * x)) % 4194304

def vec (z x : ℕ) : ℝ := (digit z x : ℝ) - 2097152

def total (z : ℕ) (xs : List ℕ) := (xs.map (digit z)).sum

def zeroTest (z s : ℕ) (xs : List ℕ) : Prop :=
  s + 4194304 * xs.length = 358612992 + 2 * total z xs
instance (z s : ℕ) (xs : List ℕ) : Decidable (zeroTest z s xs) := by
  unfold zeroTest
  infer_instance

def Checks (rows : ℕ → List ℕ) (e : ℕ) (w : Cert) : Prop :=
  digit w.d 0 ≠ 2097152 ∧
  (∀ x ∈ D, 2097152 < digit w.u x) ∧
  total w.d (List.range 171) = w.dt ∧ total w.u (List.range 171) = w.ut ∧
  ∀ i ∈ range 184, i ≠ e →
    zeroTest w.d w.dt (rows i) ∨ zeroTest w.u w.ut (rows i)

instance (rows : ℕ → List ℕ) (e : ℕ) (w : Cert) : Decidable (Checks rows e w) := by
  unfold Checks
  infer_instance

def Sparse (t : ℕ) (rows : ℕ → List ℕ) : Prop :=
  ∀ i ∈ range 184, (rows i).Nodup ∧ (rows i).toFinset = ouRow t i
instance (t : ℕ) (rows : ℕ → List ℕ) : Decidable (Sparse t rows) := by
  unfold Sparse
  infer_instance

theorem sumVec {xs : List ℕ} (h : xs.Nodup) (z : ℕ) :
    (∑ x ∈ xs.toFinset, vec z x) =
      (total z xs : ℝ) - (xs.length : ℝ) * 2097152 := by
  simp only [vec, sum_sub_distrib, sum_const, nsmul_eq_mul, List.toFinset_card_of_nodup h]
  rw [← Nat.cast_sum, List.sum_toFinset _ h]
  rfl

set_option maxHeartbeats 1500000 in
theorem test_iff {t i : ℕ} {rows : ℕ → List ℕ} (hh : Sparse t rows)
    (hi : i ∈ range 184) {z s : ℕ} (hs : total z (List.range 171) = s) :
    lin (ouRow t i) (vec z) = 0 ↔ zeroTest z s (rows i) := by
  have hall : (∑ x ∈ D, vec z x) = (s : ℝ) - 171 * 2097152 := by
    have he : (List.range 171).toFinset = D := by ext x; simp [D]
    rw [← he, sumVec List.nodup_range, hs, List.length_range]
    norm_num
  have hsub : (∑ x ∈ ouRow t i, vec z x) =
      (total z (rows i) : ℝ) - ((rows i).length : ℝ) * 2097152 := by
    rw [← (hh i hi).2, sumVec (hh i hi).1]
  have hfilter : D.filter (fun x => x ∈ ouRow t i) = ouRow t i := by
    ext x
    simp [D, ouRow, and_assoc]
  have hlin : lin (ouRow t i) (vec z) = (∑ x ∈ D, vec z x) - 2 * ∑ x ∈ ouRow t i, vec z x := by
    calc
      _ = ∑ x ∈ D, (vec z x - 2 * (if x ∈ ouRow t i then vec z x else 0)) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases h : x ∈ ouRow t i <;> simp [h] <;> ring
      _ = _ := by rw [sum_sub_distrib, ← Finset.mul_sum, ← sum_filter, hfilter]
  rw [hlin, hall, hsub]
  have he : zeroTest z s (rows i) ↔
      (s : ℝ) + 4194304 * ((rows i).length : ℝ) = 358612992 + 2 * (total z (rows i) : ℝ) := by
    unfold zeroTest
    exact_mod_cast Iff.rfl
  rw [he]
  constructor <;> intro h <;> linarith

def point (w : Cert) (b : ℝ) (x : ℕ) := 4194304 * vec w.u x + b * vec w.d x

theorem evalPoint (w : Cert) (b : ℝ) (C : Finset ℕ) :
    lin C (point w b) = 4194304 * lin C (vec w.u) + b * lin C (vec w.d) := by
  unfold lin
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ C <;> simp [h, point] <;> ring

set_option maxHeartbeats 2500000 in
theorem build {t e : ℕ} {rows : ℕ → List ℕ} {w : Cert}
    (hh : Sparse t rows) (hw : Checks rows e w) :
    ∃ x y, pos x ∧ pos y ∧ ¬eqD x y ∧ same ((table t).erase (ouRow t e)) x y ∧
      ∀ i ∈ range 184, lin (ouRow t i) x ≠ lin (ouRow t i) y ↔ ¬zeroTest w.d w.dt (rows i) := by
  obtain ⟨hn,hu,hd,ht,hb⟩ := hw
  have both (x : ℕ) (hx : x ∈ D) : 0 < point w 1 x ∧ 0 < point w (-1) x := by
    have hu' : (2097153 : ℝ) ≤ (digit w.u x : ℝ) := by
      exact_mod_cast (show 2097153 ≤ digit w.u x from hu x hx)
    have hd' : (digit w.d x : ℝ) < 4194304 := by
      exact_mod_cast (Nat.mod_lt (w.d >>> (22 * x)) (show 0 < 4194304 by decide))
    have hd0 := Nat.cast_nonneg (α := ℝ) (digit w.d x)
    unfold point vec
    constructor <;> linarith
  refine ⟨point w 1, point w (-1), fun x hx => (both x hx).1, fun x hx => (both x hx).2, ?_, ?_, ?_⟩
  · intro h
    have hz := h 0 (by decide)
    unfold point vec at hz
    apply hn
    exact_mod_cast (show (digit w.d 0 : ℝ) = 2097152 by linarith)
  · intro C hC
    obtain ⟨hne,hm⟩ := mem_erase.mp hC
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have he : i ≠ e := fun he => hne (congrArg (ouRow t) he)
    rw [evalPoint,evalPoint]
    rcases hb i hi he with h|h
    · rw [(test_iff hh hi hd).mpr h]
      ring
    · rw [(test_iff hh hi ht).mpr h]
      ring
  · intro i hi
    rw [evalPoint,evalPoint,← test_iff hh hi hd]
    exact not_congr (by constructor <;> intro h <;> linarith)

theorem deny {t e : ℕ} {rows : ℕ → List ℕ} {w : Cert}
    (hh : Sparse t rows) (hw : Checks rows e w) : ¬ F.inj pos ((table t).erase (ouRow t e)) := by
  obtain ⟨x,y,hx,hy,hne,hs,_⟩ := build hh hw
  exact fun h => hne (h x y hx hy hs)

end PH2.Plus
