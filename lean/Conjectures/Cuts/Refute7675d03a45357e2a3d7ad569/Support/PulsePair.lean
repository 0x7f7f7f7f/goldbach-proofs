import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.Common

/-!
Pair two of the triangular pulses of TriangleLogSaving.H1.
Summation of one slope recovers the height. The other slope has zero
total mass, so against a wider pulse only its oscillation matters.
-/

namespace GS03Support.PacketAux
noncomputable section
open Finset TH TH.SeedAux
open scoped Classical

structure Fits (N : ℕ) (p : Pulse) : Prop where
  left : p.w ≤ p.c
  right : p.c + p.w ≤ N
  amp : 0 ≤ p.a
  cap : p.a ≤ 1

def cross (N t : ℕ) (p q : Pulse) : ℝ :=
  ∑ x ∈ Icc 1 N, slope p x * ht q (t-x)

def Touch (t : ℕ) (p q : Pulse) : Prop :=
  Nat.dist t (p.c + q.c) ≤ p.w + q.w

variable {N t : ℕ} {p q : Pulse}

lemma Fits.singleton (hp : Fits N p) : Layout N {p} id := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mem_singleton, forall_eq, id_eq] using And.intro hp.left hp.right
  · simpa only [mem_singleton, forall_eq, id_eq] using And.intro hp.amp hp.cap
  · intro b hb c hc _ _ _
    exact (mem_singleton.mp hb).trans (mem_singleton.mp hc).symm

lemma Fits.zero (hp : Fits N p) : ∑ x ∈ Icc 1 N, slope p x = 0 := by
  simpa only [sheet, sum_singleton, id_eq] using
    (sheet_sum hp.singleton N).trans (roof_end hp.singleton le_rfl)

private lemma as_tri (hq : Fits N q) (p : Pulse) (t : ℕ) :
    cross N t p q = TH.tri (slope p) (slope q) N t := by
  refine sum_congr rfl fun i _ => ?_
  have hs : ((Icc 1 N).filter fun j => i+j ≤ t) = Icc 1 (min N (t-i)) := by
    ext j
    simp only [mem_filter, mem_Icc]
    omega
  have h := prefix_sheet hq.singleton (t-i)
  simp only [sheet, roof, sum_singleton, id_eq] at h
  rw [← h, ← hs, sum_filter]
  simp only [TH.test, mul_ite, mul_one, mul_zero]

lemma cross_comm (hp : Fits N p) (hq : Fits N q) (t : ℕ) :
    cross N t p q = cross N t q p := by
  rw [as_tri hq, as_tri hp]
  simp only [TH.tri, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_left_comm]
  simp only [TH.test, add_comm i j]

lemma cross_touch (hq : Fits N q) (h : cross N t p q ≠ 0) : Touch t p q := by
  by_contra hne
  apply h
  refine sum_eq_zero fun x _ => ?_
  by_cases h1 : slope p x = 0
  · rw [h1, zero_mul]
  by_cases h2 : ht q (t-x) = 0
  · rw [h2, mul_zero]
  have ha := live_slope h1
  have hb := live_ht h2
  have hc := hq.left
  unfold live at ha hb
  unfold Touch Nat.dist at hne
  omega

lemma cross_peak (hp : Fits N p) (hq : Fits N q)
    (hc : p.c + q.c = N + p.w) (hw : q.w = p.w) :
    0 ≤ cross N N p q := by
  refine sum_nonneg fun x hx => ?_
  by_cases h1 : slope p x = 0
  · simp [h1]
  by_cases h2 : ht q (N-x) = 0
  · simp [h2]
  obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
  have ha := live_slope h1
  have hb := live_ht h2
  unfold live at ha hb
  rw [slope_up hx1 ha.1 (by omega), ht]
  exact mul_nonneg hp.amp (mul_nonneg hq.amp (Nat.cast_nonneg _))

private lemma lip_height (ha : 0 ≤ q.a) {x y d : ℕ} (hd : Nat.dist x y ≤ d) :
    |ht q x - ht q y| ≤ q.a * d := by
  unfold Nat.dist at hd
  rcases le_total y x with h | h
  · have he : ht q x - ht q y = inc q (x-y) x := by
      rw [inc, show x-(x-y) = y by omega]
    rw [he]
    exact (inc_bound ha _ _).trans (mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans (by exact_mod_cast (show x-y ≤ d by omega))) ha)
  · rw [abs_sub_comm]
    have he : ht q y - ht q x = inc q (y-x) y := by
      rw [inc, show y-(y-x) = x by omega]
    rw [he]
    exact (inc_bound ha _ _).trans (mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans (by exact_mod_cast (show y-x ≤ d by omega))) ha)

private lemma slope_test (hp : Fits N p) (u : Seq) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∀ x, live p x → |u x| ≤ B) :
    |∑ x ∈ Icc 1 N, slope p x * u x| ≤ 2 * (p.a * p.w) * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ Icc 1 N, |slope p x| * B := by
      refine sum_le_sum fun x _ => ?_
      by_cases hs : slope p x = 0
      · simp [hs]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hu x (live_slope hs)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (pulse_abs hp.left hp.amp _) hb

lemma cross_bound (hp : Fits N p) (hq : Fits N q) (t : ℕ) :
    |cross N t p q| ≤ 2 * (p.a * p.w) * (q.a * q.w) := by
  refine slope_test hp (fun x => ht q (t-x)) (mul_nonneg hq.amp (Nat.cast_nonneg _)) ?_
  intro x _
  rw [ht, abs_mul, abs_of_nonneg hq.amp, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) hq.amp

lemma cross_osc (hp : Fits N p) (hq : Fits N q) (t : ℕ) :
    |cross N t p q| ≤ 2 * (p.a * p.w) * (q.a * p.w) := by
  let u := fun x => ht q (t-x) - ht q (t-p.c)
  have he : cross N t p q = ∑ x ∈ Icc 1 N, slope p x * u x := by
    simp only [u, cross, mul_sub, sum_sub_distrib, ← sum_mul, hp.zero, zero_mul, sub_zero]
  rw [he]
  refine slope_test hp u (mul_nonneg hq.amp (Nat.cast_nonneg _)) ?_
  intro x hx
  exact lip_height hq.amp (by unfold live at hx; unfold Nat.dist; omega)

lemma cross_lip (hp : Fits N p) (hq : Fits N q) (t : ℕ) :
    |cross N t p q - cross N N p q| ≤
      2 * (p.a * p.w) * (q.a * (Nat.dist t N : ℝ)) := by
  rw [cross, cross, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  refine slope_test hp (fun x => ht q (t-x) - ht q (N-x))
    (mul_nonneg hq.amp (Nat.cast_nonneg _)) ?_
  exact fun x _ => lip_height hq.amp (by unfold Nat.dist; omega)

def row {ι : Type} (N t : ℕ) (s : Finset ι) (f : ι → Pulse) (b : ι) : ℝ :=
  ∑ c ∈ s, cross N t (f b) (f c)

theorem sum_rows {ι : Type} {s : Finset ι} {f : ι → Pulse}
    (L : Layout N s f) (t : ℕ) :
    S (sheet s f) N t = ∑ b ∈ s, row N t s f b := by
  rw [S]
  simp_rw [prefix_sheet L]
  have he :
      (∑ i ∈ Icc 1 (min N t), sheet s f i * roof s f (t-i)) =
      ∑ i ∈ Icc 1 N, sheet s f i * roof s f (t-i) := by
    apply sum_subset
    · intro i hi
      simp only [mem_Icc] at hi ⊢
      omega
    · intro i hi hn
      simp only [mem_Icc] at hi hn
      rw [show t-i=0 by omega, roof_zero L, mul_zero]
  rw [he]
  simp only [sheet, sum_mul]
  simp only [roof, row, cross, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end
end GS03Support.PacketAux
