import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace UL
open Complex
def pol (z : ℂ) := (0 < z.re ↔ 0 < z.im)
def big (b : ℝ) (z : ℂ) := ‖z‖ = 1 ∧ b < |z.re| ∧ |z.re| < 3*b
def tiny (b : ℝ) (z : ℂ) := ‖z‖ = 1 ∧ |z.re| < b

lemma circle {z : ℂ} (h : ‖z‖ = 1) : z.re^2 + z.im^2 = 1 := by
  simpa [h, pow_two] using ((Complex.sq_norm z).trans (Complex.normSq_apply z)).symm

lemma gap {b : ℝ} (hb : 0 < b) (_hc : b ≤ 1/4)
    {z w : ℂ} (hz : tiny b z) (hw : tiny b w) :
    1 - 2*b^2 < |(z*w).re| := by
  have aux : ∀ t, tiny b t → 1-b^2 < t.im^2 := by
    intro t ht
    nlinarith [circle ht.1, sq_abs t.re, ht.2, abs_nonneg t.re]
  have hr : |z.re*w.re| < b*b := by
    rw [abs_mul]
    exact mul_lt_mul' hz.2.le hw.2 (abs_nonneg _) hb
  have hi : 1-b^2 < |z.im*w.im| := by
    rw [abs_mul]
    rcases le_total |z.im| |w.im| with h|h
    · nlinarith [aux z hz, sq_abs z.im, mul_le_mul_of_nonneg_left h (abs_nonneg z.im)]
    · nlinarith [aux w hw, sq_abs w.im, mul_le_mul_of_nonneg_right h (abs_nonneg w.im)]
  rw [mul_re]
  linarith [abs_sub_abs_le_abs_sub (z.re*w.re) (z.im*w.im),
    abs_sub_abs_le_abs_sub (z.im*w.im) (z.re*w.re), abs_sub_comm (z.re*w.re) (z.im*w.im)]

lemma strong {b : ℝ} (hb : 0 < b) (hc : b ≤ 1/4) {z : ℂ} (hz : big b z) :
    (z.re < -b ∨ b < z.re) ∧ (z.im < -b ∨ b < z.im) := by
  refine ⟨lt_abs.mp hz.2.1 |>.symm.imp (fun h => by linarith) id, ?_⟩
  by_contra! h
  have h1 := hz.2.2
  nlinarith [circle hz.1, sq_abs z.re, abs_nonneg z.re,
    mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h.1),
    mul_nonneg (sub_nonneg.mpr h1.le) (show 0 ≤ 3*b+|z.re| by positivity)]

lemma flip {b : ℝ} (hb : 0 < b) (hc : b ≤ 1/4)
    {z w u v : ℂ} (hz : big b z) (hw : big b w)
    (hu : tiny b u) (hv : tiny b v) (e : z*w = u*v) :
    pol z ↔ ¬ pol w := by
  have g := gap hb hc hu hv
  rw [← e, mul_re] at g
  have A := strong hb hc hz
  have B := strong hb hc hw
  have d := circle hz.1
  have f := circle hw.1
  have small : ∀ x : ℝ, x^2 < 4*b^2 → -2*b < x ∧ x < 2*b := by
    intro x hx
    constructor <;> nlinarith
  unfold pol
  rcases lt_abs.mp g with g|g
  · have r := small (z.re-w.re) (by nlinarith [sq_nonneg (z.im+w.im)])
    have i := small (z.im+w.im) (by nlinarith [sq_nonneg (z.re-w.re)])
    grind
  · have r := small (z.re+w.re) (by nlinarith [sq_nonneg (z.im-w.im)])
    have i := small (z.im-w.im) (by nlinarith [sq_nonneg (z.re+w.re)])
    grind

def V (m : ℕ) := Finset.Icc 1 m
def edge (m i j : ℕ) := if j=i+1 ∨ (i=1 ∧ j=m) then 1 else 0
def count (m i j k : ℕ) := edge m i j + edge m i k + edge m j k
def target (m : ℕ) (a : ℝ) (i j k : ℕ) : ℝ :=
  if count m i j k = 1 then (if i=1 ∧ k=m then -a else a) else 0
abbrev Mat := ℕ → ℕ → ℂ
def T (H : Mat) (i j k : ℕ) := H i j * H j k * H k i
def Shape (S : Finset ℕ) (H : Mat) :=
  (∀ i ∈ S, H i i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    H j i = star (H i j) ∧ ‖H i j‖ = 1
def Tri (S : Finset ℕ) (P : ℕ → ℕ → ℕ → Prop) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i < j → j < k → P i j k
lemma rot (H : Mat) (i j k : ℕ) : T H i j k = T H j k i := by unfold T; ring
lemma cancel {m : ℕ} {H : Mat} (s : Shape (V m) H)
    {i j : ℕ} (hi : i ∈ V m) (hj : j ∈ V m) (h : i ≠ j) :
    H i j * H j i = 1 := by
  obtain ⟨e,n⟩ := s.2 i hi j hj h
  rw [e, star_def, mul_conj, ← Complex.sq_norm, n]
  simp
lemma tetra {m : ℕ} {H : Mat} (s : Shape (V m) H)
    {i j k l : ℕ} (hi : i ∈ V m) (hj : j ∈ V m) (hk : k ∈ V m) (hl : l ∈ V m)
    (h : i ≠ k) (g : j ≠ l) :
    T H i j k * T H i k l = T H i j l * T H j k l := by
  unfold T
  linear_combination H i j * H j k * H k l * H l i * (cancel s hi hk h - cancel s hj hl g)

def pt (m n : ℕ) := n % m + 1
lemma wrap {m n : ℕ} (_hm : 0 < m) (hn : n < m+m) :
    pt m n = if n < m then n+1 else n-m+1 := by
  unfold pt
  split
  · rw [Nat.mod_eq_of_lt (by omega : n < m)]
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ n), Nat.mod_eq_of_lt (by omega : n-m < m)]

def Classify (b : ℝ) (n : ℕ) (z : ℂ) := if n = 1 then big b z else tiny b z
lemma sorted {m : ℕ} {a x : ℝ} {H : Mat} (s : Shape (V m) H)
    (t : Tri (V m) (fun i j k => |(T H i j k).re - target m a i j k| ≤ x))
    (hx : x < a/2) {i j k : ℕ} (hi : 1 ≤ i) (hk : k ≤ m) (ij : i < j) (jk : j < k) :
    Classify (a/2) (count m i j k) (T H i j k) := by
  have u : i ∈ V m := Finset.mem_Icc.mpr ⟨hi, by omega⟩
  have v : j ∈ V m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have w : k ∈ V m := Finset.mem_Icc.mpr ⟨by omega, hk⟩
  have n : ‖T H i j k‖ = 1 := by
    rw [T, norm_mul, norm_mul, (s.2 i u j v ij.ne).2, (s.2 j v k w jk.ne).2,
      (s.2 k w i u (by omega)).2, one_mul, one_mul]
  have p := abs_lt.mp (lt_of_le_of_lt (t i u j v k w ij jk) hx)
  unfold Classify
  unfold target at p
  split
  · rename_i h
    rw [ite_eq_left h] at p
    refine ⟨n, ?_, ?_⟩
    · split at p
      · exact lt_abs.mpr (.inr (by linarith))
      · exact lt_abs.mpr (.inl (by linarith))
    · split at p <;> apply abs_lt.mpr <;> constructor <;> linarith
  · rename_i h
    rw [ite_eq_right h, sub_zero] at p
    exact ⟨n, abs_lt.mpr p⟩
lemma cyclic {m : ℕ} {a x : ℝ} {H : Mat} (s : Shape (V m) H)
    (t : Tri (V m) (fun i j k => |(T H i j k).re - target m a i j k| ≤ x))
    (hx : x < a/2) {i j k : ℕ} (ij : i < j) (jk : j < k) (ki : k+1 < i+m)
    (km : k < m+m) :
    Classify (a/2) ((if j=i+1 then 1 else 0)+(if k=j+1 then 1 else 0))
      (T H (pt m i) (pt m j) (pt m k)) := by
  rw [wrap (by omega) (by omega : i < m+m), wrap (by omega) (by omega : j < m+m),
      wrap (by omega) km]
  by_cases p : k < m
  · rw [ite_eq_left p, ite_eq_left (by omega : i < m), ite_eq_left (by omega : j < m)]
    convert sorted s t hx (i:=i+1) (j:=j+1) (k:=k+1) (by omega) (by omega) (by omega) (by omega) using 1
    unfold count edge
    split_ifs <;> omega
  rw [ite_eq_right p]
  by_cases q : j < m
  · rw [ite_eq_left q, ite_eq_left (by omega : i < m), rot, rot]
    convert sorted s t hx (i:=k-m+1) (j:=i+1) (k:=j+1) (by omega) (by omega) (by omega) (by omega) using 1
    unfold count edge
    split_ifs <;> omega
  rw [ite_eq_right q]
  by_cases z : i < m
  · rw [ite_eq_left z, rot]
    convert sorted s t hx (i:=j-m+1) (j:=k-m+1) (k:=i+1) (by omega) (by omega) (by omega) (by omega) using 1
    unfold count edge
    split_ifs <;> omega
  · rw [ite_eq_right z]
    convert sorted s t hx (i:=i-m+1) (j:=j-m+1) (k:=k-m+1) (by omega) (by omega) (by omega) (by omega) using 1
    unfold count edge
    split_ifs <;> omega

def paint (m : ℕ) (H : Mat) (i : ℕ) := pol (T H (pt m i) (pt m (i+1)) (pt m (i+3)))
lemma step {m : ℕ} {a x : ℝ} {H : Mat} (s : Shape (V m) H)
    (t : Tri (V m) (fun i j k => |(T H i j k).re - target m a i j k| ≤ x))
    (hx : x < a/2) (ha : 0 < a) (hb : a ≤ 1/2) (hm : 9 ≤ m)
    (n : ℕ) (hn : n < m) : paint m H n ↔ ¬paint m H (n+1) := by
  let f := fun r => pt m (n+r)
  have mem (r : ℕ) : f r ∈ V m :=
    Finset.mem_Icc.mpr ⟨by unfold f pt; omega, Nat.mod_lt _ (by omega : 0 < m)⟩
  have ne (r u : ℕ) (h : r < u) (g : u ≤ 6) : f r ≠ f u := by
    unfold f
    rw [wrap (by omega) (by omega : n+r < m+m), wrap (by omega) (by omega : n+u < m+m)]
    split_ifs <;> omega
  have C (r u v : ℕ) (h : r < u) (g : u < v) (w : v ≤ 6) :
      Classify (a/2) ((if u=r+1 then 1 else 0)+(if v=u+1 then 1 else 0))
        (T H (f r) (f u) (f v)) := by
    simpa only [f, Nat.add_assoc, Nat.add_right_inj] using
      cyclic s t hx (i:=n+r) (j:=n+u) (k:=n+v) (by omega) (by omega) (by omega) (by omega)
  have pos : 0 < a/2 := by linarith
  have cap : a/2 ≤ 1/4 := by linarith
  have swap (r : ℕ) (lo : 3 ≤ r) (hi : r ≤ 4) :
      pol (T H (f 0) (f 1) (f r)) ↔ ¬pol (T H (f 0) (f 6) (f 1)) := by
    have A : big (a/2) (T H (f 0) (f 1) (f r)) := by
      simpa [Classify, show r ≠ 2 by omega] using C 0 1 r (by decide) (by omega) (by omega)
    have B : tiny (a/2) (T H (f 1) (f r) (f 6)) := by
      simpa [Classify, show r ≠ 2 by omega, show 6 ≠ r+1 by omega] using
        C 1 r 6 (by omega) (by omega) (by decide)
    have D : tiny (a/2) (T H (f 0) (f r) (f 6)) := by
      simpa [Classify, show r ≠ 1 by omega, show 6 ≠ r+1 by omega] using
        C 0 r 6 (by omega) (by omega) (by decide)
    have R : big (a/2) (T H (f 0) (f 6) (f 1)) := by
      have E : big (a/2) (T H (f 0) (f 1) (f 6)) := C 0 1 6 (by decide) (by decide) (by decide)
      have eq : T H (f 0) (f 6) (f 1) = star (T H (f 0) (f 1) (f 6)) := by
        unfold T
        rw [star_mul, star_mul, ← (s.2 _ (mem 0) _ (mem 1) (ne 0 1 (by decide) (by decide))).1,
          ← (s.2 _ (mem 1) _ (mem 6) (ne 1 6 (by decide) (by decide))).1,
          ← (s.2 _ (mem 6) _ (mem 0) (ne 0 6 (by decide) (by decide)).symm).1]
        ring
      rw [eq]
      simpa [big, star_def] using E
    have rev : T H (f r) (f 0) (f 6) = star (T H (f 0) (f r) (f 6)) := by
      unfold T
      rw [star_mul, star_mul, ← (s.2 _ (mem 0) _ (mem r) (ne 0 r (by omega) (by omega))).1,
          ← (s.2 _ (mem r) _ (mem 6) (ne r 6 (by omega) (by decide))).1,
          ← (s.2 _ (mem 6) _ (mem 0) (ne 0 6 (by decide) (by decide)).symm).1]
      ring
    have D' : tiny (a/2) (T H (f r) (f 0) (f 6)) := by
      rw [rev]
      simpa [tiny, star_def] using D
    apply flip pos cap A R B D'
    rw [rot H (f 0) (f 1), ← rot H (f 1) (f 0)]
    exact tetra s (mem 1) (mem r) (mem 0) (mem 6)
      (ne 0 1 (by decide) (by decide)).symm (ne r 6 (by omega) (by decide))
  change pol (T H (f 0) (f 1) (f 3)) ↔ ¬pol (T H (f 1) (f 2) (f 4))
  rw [swap 3 (by decide) (by decide), ← swap 4 (by decide) (by decide)]
  apply flip pos cap (show big (a/2) _ from C 0 1 4 (by decide) (by decide) (by decide))
    (show big (a/2) _ from C 1 2 4 (by decide) (by decide) (by decide))
    (show tiny (a/2) _ from C 0 2 4 (by decide) (by decide) (by decide))
    (show tiny (a/2) _ from C 0 1 2 (by decide) (by decide) (by decide))
  simpa only [← rot H (f 4) (f 0) (f 1), ← rot H (f 4) (f 1) (f 2),
    ← rot H (f 4) (f 0) (f 2)] using
    tetra s (mem 4) (mem 0) (mem 1) (mem 2)
      (ne 1 4 (by decide) (by decide)).symm (ne 0 2 (by decide) (by decide))

lemma lower {m : ℕ} {a x : ℝ} {H : Mat} (s : Shape (V m) H)
    (t : Tri (V m) (fun i j k => |(T H i j k).re - target m a i j k| ≤ x))
    (ha : 0 < a) (hb : a ≤ 1/2) (hm : 9 ≤ m) (odd : Odd m) : a/2 ≤ x := by
  by_contra! hx
  have e := step s t hx ha hb hm
  have same (r : ℕ) (h : 2*r ≤ m) : paint m H (2*r) ↔ paint m H 0 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, ← ih (by omega)]
      have A := e (2*r) (by omega)
      have B := e (2*r+1) (by omega)
      tauto
  have cycle : paint m H m ↔ paint m H 0 := by
    simp [paint, pt]
  obtain ⟨r,hr⟩ := odd
  have A := same r (by omega)
  have B := e (2*r) (by omega)
  rw [← hr] at B
  tauto
open Complex
abbrev Lab := ℕ → ℕ → ℤ
noncomputable def phase (t : ℝ) (e s : ℤ) : ℂ := s * I * exp (-(↑t * e) * I)
noncomputable def matrix (t : ℝ) (e s : Lab) : Mat := fun i j =>
  if i < j then phase t (e i j) (s i j)
  else if j < i then star (phase t (e j i) (s j i)) else 0
lemma good (t : ℝ) (e s : Lab) (hs : ∀ i j, s i j = 1 ∨ s i j = -1)
    (S : Finset ℕ) : Shape S (matrix t e s) := by
  have unit (i j : ℕ) : ‖phase t (e i j) (s i j)‖ = 1 := by
    rcases hs i j with h|h <;> simp [phase, h, norm_exp]
  refine ⟨fun i _ => by simp [matrix], ?_⟩
  intro i _ j _ h
  rcases lt_or_gt_of_ne h with l|l <;> simp [matrix, l, l.not_gt, unit]

def score (e s : Lab) (i j k : ℕ) : ℤ :=
  s i j * s j k * s i k * (e i j + e j k - e i k)
lemma reading (t : ℝ) (e s : Lab) {i j k : ℕ} (ij : i < j) (jk : j < k) :
    (T (matrix t e s) i j k).re =
    (s i j : ℝ) * s j k * s i k * Real.sin (t * (e i j + e j k - (e i k : ℝ))) := by
  have ik := ij.trans jk
  simp only [T, matrix, ite_eq_left ij, ite_eq_left jk, ite_eq_right ik.not_gt, ite_eq_left ik,
    phase, star_def, map_mul, ← exp_conj, map_neg, conj_ofReal, map_intCast, conj_I]
  let u : ℝ := t * (e i j + e j k - (e i k : ℝ))
  have E : exp (-(↑t * e i j) * I) * exp (-(↑t * e j k) * I) *
      exp (-(↑t * e i k) * -I) = exp (↑(-u) * I) := by
    rw [← exp_add, ← exp_add]
    congr 1
    unfold u
    push_cast
    ring
  have F : (↑(s i j) * I * exp (-(↑t * e i j) * I) *
      (↑(s j k) * I * exp (-(↑t * e j k) * I)) *
      (↑(s i k) * -I * exp (-(↑t * e i k) * -I))) =
      ↑((s i j : ℝ) * s j k * s i k) * I * exp (↑(-u) * I) := by
    rw [← E]
    push_cast
    linear_combination - (s i j : ℂ) * s j k * s i k * I * exp (-(↑t * e i j) * I) *
      exp (-(↑t * e j k) * I) * exp (-(↑t * e i k) * -I) * I_mul_I
  rw [F]
  rw [mul_re, exp_ofReal_mul_I_im]
  simp [u]

def code (m i j k : ℕ) : ℤ :=
  if count m i j k = 1 then (if i=1 ∧ k=m then -1 else 1) else 0
lemma realize {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (e s : Lab)
    (hs : ∀ i j, s i j = 1 ∨ s i j = -1)
    {i j k : ℕ} (ij : i < j) (jk : j < k)
    (h : score e s i j k = 0 ∨ score e s i j k = 1 ∨ score e s i j k = -1) :
    (T (matrix (Real.arcsin a) e s) i j k).re = (score e s i j k : ℝ) * a := by
  rw [reading _ _ _ ij jk]
  have hsin := Real.sin_arcsin (show -1 ≤ a by linarith) hb
  have d : e i j + e j k - e i k = 0 ∨ e i j + e j k - e i k = 1 ∨
      e i j + e j k - e i k = -1 := by
    unfold score at h
    rcases hs i j with u|u <;> rcases hs j k with v|v <;> rcases hs i k with w|w <;>
      rw [u,v,w] at h <;> simp at h <;> omega
  unfold score
  rcases d with r|r|r <;> rw [r] <;>
    have q := congrArg (fun z : ℤ => (z : ℝ)) r <;> push_cast at q <;>
    simp [q, hsin]

def Exact (m : ℕ) (a : ℝ) (S : Finset ℕ) :=
  ∃ H, Shape S H ∧ Tri S (fun i j k => (T H i j k).re = target m a i j k)
lemma build {m : ℕ} {a : ℝ} {S : Finset ℕ} (ha : 0 < a) (hb : a ≤ 1/2) (e s : Lab)
    (hs : ∀ i j, s i j = 1 ∨ s i j = -1)
    (h : Tri S (fun i j k => score e s i j k = code m i j k)) :
    Exact m a S := by
  refine ⟨_,good (Real.arcsin a) e s hs S, ?_⟩
  intro i u j v k w ij jk
  have E := h i u j v k w ij jk
  rw [realize ha.le (by linarith) e s hs ij jk, E]
  · unfold code target
    split_ifs <;> simp
  · rw [E]
    unfold code
    split_ifs <;> simp

def alt (r i : ℕ) : ℤ := if (i + if r ≤ i then 1 else 0) % 2 = 0 then 1 else -1
def cut (m r : ℕ) : Lab := fun i j =>
  if j=i+1 then alt r i else if i=1 ∧ j=m then -alt r m else 0
def sg (e : Lab) : Lab := fun i j => if e i j = -1 then -1 else 1
set_option maxHeartbeats 800000 in
lemma cut_ok {m r i j k : ℕ} (hm : 5 ≤ m) (odd : Odd m)
    (rl : 1 ≤ r) (rh : r ≤ m) (il : 1 ≤ i) (kh : k ≤ m)
    (ir : i ≠ r) (jr : j ≠ r) (kr : k ≠ r) (ij : i < j) (jk : j < k) :
    score (cut m r) (sg (cut m r)) i j k = code m i j k := by
  obtain ⟨z,hz⟩ := odd
  have A : ¬(i=1 ∧ j=m) := by omega
  have B : ¬(j=1 ∧ k=m) := by omega
  have C : k ≠ i+1 := by omega
  simp only [score, sg, cut, code, count, edge, A, B, C, or_false, false_or,
    ite_false]

  have val (q : ℕ) : alt r q = 1 ∨ alt r q = -1 := by unfold alt; split_ifs <;> norm_num
  have X : j=i+1 → alt r i = -alt r j := by unfold alt; split_ifs <;> omega
  have Y : i=1 → k=m → alt r i = -alt r m := by unfold alt; split_ifs <;> omega
  have Z : k=j+1 → k=m → alt r j = -alt r m := by unfold alt; split_ifs <;> omega
  by_cases x : j=i+1 <;> by_cases y : k=j+1 <;> by_cases w : i=1 ∧ k=m
  · omega
  · simp only [ite_eq_left x, ite_eq_left y, ite_eq_right w]
    rw [X x]
    norm_num
  · simp only [ite_eq_left x, ite_eq_right y, ite_eq_left w]
    rw [Y w.1 w.2]
    norm_num
  · simp only [ite_eq_left x, ite_eq_right y, ite_eq_right w]
    rcases val i with p|p <;> norm_num [p]
  · simp only [ite_eq_right x, ite_eq_left y, ite_eq_left w]
    rw [Z y w.2]
    norm_num
  · simp only [ite_eq_right x, ite_eq_left y, ite_eq_right w]
    rcases val j with p|p <;> norm_num [p]
  · simp only [ite_eq_right x, ite_eq_right y, ite_eq_left w]
    rcases val m with p|p <;> norm_num [p]
  · simp only [ite_eq_right x, ite_eq_right y, ite_eq_right w]
    norm_num

def se (m : ℕ) : Lab := fun i j =>
  if m=5 then if 10*i+j ∈ ([24,34,35] : List ℕ) then -1 else 0
  else if 10*i+j ∈ ([24,26,34,37,56,57] : List ℕ) then -1
  else if 10*i+j ∈ ([25,45,47] : List ℕ) then 1 else 0
def ss (m : ℕ) : Lab := fun i j =>
  if 10*i+j ∈ (if m=5 then [23,24,34] else [23,24,26,34,47,56] : List ℕ)
  then -1 else 1
lemma small_ok {m : ℕ} (h : m=5 ∨ m=7) :
    Tri (V m) (fun i j k => score (se m) (ss m) i j k = code m i j k) := by
  unfold Tri V
  rcases h with rfl|rfl <;> decide +kernel

def upperE (m : ℕ) : Lab := fun i j => if i=1 ∧ j=m then 3 else 1
lemma upper {m : ℕ} {a : ℝ} (ha : 0 < a) (hb : a ≤ 1/2) :
    ∃ H, Shape (V m) H ∧ Tri (V m) (fun i j k =>
      |(T H i j k).re - target m a i j k| ≤ a/2) := by
  have hs : ∀ _ _ : ℕ, (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := fun _ _ => .inl rfl
  refine ⟨_,good (Real.arcsin (a/2)) (upperE m) (fun _ _ => 1) hs _, ?_⟩
  intro i u j v k w ij jk
  have il := (Finset.mem_Icc.mp u).1
  have kh := (Finset.mem_Icc.mp w).2
  have E : score (upperE m) (fun _ _ => 1) i j k = if i=1 ∧ k=m then -1 else 1 := by
    simp [score, upperE, show j ≠ m by omega, show j ≠ 1 by omega]
    split <;> norm_num
  rw [realize (by linarith : 0 ≤ a/2) (by linarith) _ _ hs ij jk, E]
  · unfold target
    split_ifs <;> norm_num <;> rw [abs_le] <;> constructor <;> linarith
  · rw [E]
    split <;> simp
end UL
open UL
namespace Conjectures.TriangleLogSaving
theorem Ul02 :
open scoped Classical in
let shape := fun (S : Finset ℕ) (H : ℕ → ℕ → ℂ) =>
 (∀ i ∈ S, H i i = 0) ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
  H j i = star (H i j) ∧ ‖H i j‖ = 1
let tri := fun (S : Finset ℕ) (P : ℕ → ℕ → ℕ → Prop) =>
 ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i < j → j < l → P i j l
let val := fun (H : ℕ → ℕ → ℂ) (i j l : ℕ) => (H i j * H j l * H l i).re
let exactOn := fun (c : ℕ → ℕ → ℕ → ℝ) (S : Finset ℕ) =>
 ∃ H, shape S H ∧ tri S (fun i j l => val H i j l = c i j l)
∀ m : ℕ, 5 ≤ m → Odd m → ∀ a : ℝ, 0 < a → a ≤ 1/2 →
let V := Finset.Icc 1 m
let edge := fun i j : ℕ => if j=i+1 ∨ (i=1 ∧ j=m) then (1:ℕ) else 0
let c := fun i j k : ℕ =>
 if edge i j + edge i k + edge j k = 1 then
  (if i=1 ∧ k=m then -a else a) else 0
let fit := fun x : ℝ => 0 ≤ x ∧ ∃ H, shape V H ∧ tri V (fun i j k => |val H i j k - c i j k| ≤ x)
(∀ S : Finset ℕ, S ⊂ V → exactOn c S) ∧
((m=5 ∨ m=7) → exactOn c V) ∧
(9 ≤ m → fit (a/2) ∧ ∀ x, fit x → a/2 ≤ x) := by
  dsimp only
  intro m hm odd a ha hb
  refine ⟨?_, ?_, ?_⟩
  · intro S sub
    obtain ⟨r,rv,rs⟩ := Finset.exists_of_ssubset sub
    obtain ⟨rl,rh⟩ := Finset.mem_Icc.mp rv
    apply build (m:=m) ha hb (cut m r) (sg (cut m r)) (by
      intro i j
      unfold sg
      split <;> simp)
    intro i u j v k w ij jk
    exact cut_ok hm odd rl rh (Finset.mem_Icc.mp (sub.1 u)).1 (Finset.mem_Icc.mp (sub.1 w)).2
      (fun e => rs (e ▸ u)) (fun e => rs (e ▸ v)) (fun e => rs (e ▸ w)) ij jk
  · intro h
    exact build ha hb (se m) (ss m) (by intro i j; unfold ss; split_ifs <;> norm_num) (small_ok h)
  · intro h
    refine ⟨⟨by linarith, upper ha hb⟩, ?_⟩
    rintro x ⟨_,H,s,t⟩
    exact lower (m:=m) (a:=a) (x:=x) s t ha hb h odd
end Conjectures.TriangleLogSaving
