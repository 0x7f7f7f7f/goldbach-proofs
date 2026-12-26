import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2Growth

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, RankCircuits.NSA.StdPart,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Growth
open Conjectures.Bsd.ShaInitialV2.W1 (Scale)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
namespace EmbedStd

theorem estimates (a : ℝ) :
    Grow 2 (up a : K) 1 ∧ ((up a : K) = 0 ∨ Grow 2 1 (up a : K)) := by
  refine ⟨bounded a, or_iff_not_imp_left.mpr fun ha => ?_⟩
  have h := bounded (K := K) (a⁻¹)
  rw [inv] at h
  simpa [ha] using h.mul (Grow.refl (up a : K))

lemma hyper (a : ℝ) : up a = std a := rfl
lemma residue (g : Scale) (a : ℝ) : up a = g.ofReal a := rfl

lemma gap (a b : ℝ) :
    AlmostEq 2 (up a : K) (up b) ↔ (up a : K) = up b := by
  refine ⟨fun h => ?_, fun h => h ▸ AlmostEq.refl _⟩
  rcases (estimates (K:=K) (a-b)).2 with e|e
  · rw [sub] at e
    exact sub_eq_zero.mp e
  · rw [sub] at e
    exact (h e).elim

end EmbedStd

namespace St
variable (g : Scale)

lemma cast_zero : g.ofReal (0) = 0 :=
  EmbedStd.zero (K:=g.R)
lemma cast_one : g.ofReal (1) = 1 :=
  EmbedStd.one (K:=g.R)
lemma cast_ofNat (n : ℕ) [n.AtLeastTwo] : g.ofReal (ofNat(n)) = ofNat(n) :=
  EmbedStd.ofNat (K:=g.R) n
lemma cast_natCast (n : ℕ) : g.ofReal (↑n) = ↑n :=
  EmbedStd.natCast (K:=g.R) n
lemma cast_intCast (n : ℤ) : g.ofReal (↑n) = ↑n :=
  EmbedStd.intCast (K:=g.R) n
lemma cast_ratCast (n : ℚ) : g.ofReal (↑n) = ↑n :=
  EmbedStd.ratCast (K:=g.R) n
lemma cast_neg (a : ℝ) : g.ofReal (-a) = -(g.ofReal a) :=
  EmbedStd.neg (K:=g.R) a
lemma cast_inv (a : ℝ) : g.ofReal (a⁻¹) = (g.ofReal a)⁻¹ :=
  EmbedStd.inv (K:=g.R) a
lemma cast_abs (a : ℝ) : g.ofReal (|a|) = |(g.ofReal a)| :=
  EmbedStd.abs (K:=g.R) a
lemma cast_add (a b : ℝ) : g.ofReal (a+b) = (g.ofReal a)+(g.ofReal b) :=
  EmbedStd.add (K:=g.R) a b
lemma cast_mul (a b : ℝ) : g.ofReal (a*b) = (g.ofReal a)*(g.ofReal b) :=
  EmbedStd.mul (K:=g.R) a b
lemma cast_sub (a b : ℝ) : g.ofReal (a-b) = (g.ofReal a)-(g.ofReal b) :=
  EmbedStd.sub (K:=g.R) a b
lemma cast_div (a b : ℝ) : g.ofReal (a/b) = (g.ofReal a)/(g.ofReal b) :=
  EmbedStd.div (K:=g.R) a b
lemma cast_pow (a : ℝ) (n : ℕ) : g.ofReal (a^n) = (g.ofReal a)^n :=
  EmbedStd.pow (K:=g.R) a n
lemma cast_min (a b : ℝ) : g.ofReal (min a b) = min (g.ofReal a) (g.ofReal b) :=
  EmbedStd.min (K:=g.R) a b
lemma cast_max (a b : ℝ) : g.ofReal (max a b) = max (g.ofReal a) (g.ofReal b) :=
  EmbedStd.max (K:=g.R) a b

lemma cast_mono : StrictMono g.ofReal := EmbedStd.mono (K:=g.R)
lemma cast_inj (a b) : g.ofReal a = g.ofReal b ↔ a = b := EmbedStd.eq (K:=g.R) ..
lemma cast_le (a b) : g.ofReal a ≤ g.ofReal b ↔ a ≤ b := EmbedStd.le (K:=g.R) ..
lemma cast_lt (a b) : g.ofReal a < g.ofReal b ↔ a < b := EmbedStd.lt (K:=g.R) ..

theorem estimates (a : ℝ) :
    Grow 2 (g.ofReal a) 1 ∧ (g.ofReal a = 0 ∨ Grow 2 1 (g.ofReal a)) :=
  EmbedStd.estimates (K:=g.R) a

end St

open EmbedStd (up)
variable {x y : K} {a b : ℝ}

lemma HasSt.bdd (h : HasSt x a) : Grow 2 x 1 :=
  AlmostEq.bounded h (EmbedStd.bounded a)

lemma bdd_by_real (h : Grow 2 x 1) : ∃ a, |x| ≤ up a := by
  obtain ⟨n,h⟩ := h
  exact ⟨2^n, by rw [EmbedStd.pow, EmbedStd.ofNat]; simpa using h⟩

lemma tiny_of_le_real (h : ∀ a : ℝ, 0 < a → |x| ≤ up a) : Much 2 x 1 := by
  rintro ⟨n,hn⟩
  have t := h (1/2 / 2^n) (by positivity)
  rw [EmbedStd.div, EmbedStd.div, EmbedStd.one, EmbedStd.pow, EmbedStd.ofNat] at t
  have z := (le_div_iff₀' (by positivity : (0:K)<2^n)).mp t
  have r : (1:K) ≤ 2^n * |x| := by simpa using hn
  exact (by norm_num : ¬(1:K) ≤ 1/2) (r.trans z)

lemma has_sts (h : Grow 2 x 1) : HasSt x (sts x) := by
  let S : Set ℝ := {a | up a ≤ x}
  obtain ⟨a,ha⟩ := bdd_by_real h
  have se : S.Nonempty := by
    refine ⟨-a, ?_⟩
    change up (-a) ≤ _
    rw [EmbedStd.neg]
    exact (abs_le.mp ha).1
  have sb : BddAbove S := ⟨a, fun b hb => (EmbedStd.le ..).mp
    (le_trans (by exact hb) (abs_le.mp ha).2)⟩
  apply tiny_of_le_real
  intro e he
  have bot : up (sts x - e) ≤ x := by
    obtain ⟨b,bm,bw⟩ := exists_lt_of_lt_csSup se (sub_lt_self (sts x) he)

    exact ((EmbedStd.le ..).mpr bw.le).trans bm
  have top : x ≤ up (sts x + e) := by
    by_contra! q
    exact (lt_add_of_pos_right (sts x) he).not_ge (le_csSup sb q.le)
  rw [EmbedStd.add] at top
  rw [EmbedStd.sub] at bot
  exact abs_le.mpr ⟨by linarith only [bot], by linarith only [top]⟩

namespace HasSt

lemma eq (h : HasSt x a) (k : HasSt y b) : a = b ↔ AlmostEq 2 x y := by
  rw [← EmbedStd.eq (K:=K), ← EmbedStd.gap]
  exact (AlmostEq.congr h k).symm

lemma le (h : HasSt x a) (k : HasSt y b) : a ≤ b ↔ AlmostLE 2 x y := by
  rw [← EmbedStd.le (K:=K), AlmostEq.congr_le h k]
  exact ⟨AlmostLE.of_le, fun e => e.le_of_gap (EmbedStd.gap a b).mp⟩

lemma lt (h : HasSt x a) (k : HasSt y b) : a < b ↔ ¬ AlmostLE 2 y x := by
  rw [← k.le h, not_le]

lemma unique (h : HasSt x a) (k : HasSt x b) : a = b := (h.eq k).mpr (.refl _)
lemma sts_eq (h : HasSt x a) : sts x = a := (has_sts h.bdd).unique h

lemma of_up (a : ℝ) : HasSt (up a : K) a := AlmostEq.refl _
lemma ofReal (g : Scale) (a : ℝ) : HasSt (g.ofReal a) a := of_up (K:=g.R) _
lemma of_std (a : ℝ) : HasSt (std a) a := of_up (K:=Hy ℝ) _
lemma of_approx (h : HasSt x a) (k : AlmostEq 2 y x) : HasSt y a := AlmostEq.trans k h

lemma zero : HasSt (0 : K) (0) := by
  rw [HasSt, EmbedStd.zero]
  exact AlmostEq.refl _
lemma one : HasSt (1 : K) (1) := by
  rw [HasSt, EmbedStd.one]
  exact AlmostEq.refl _
lemma ofNat (n : ℕ) [n.AtLeastTwo] : HasSt (ofNat(n) : K) (ofNat(n)) := by
  rw [HasSt, EmbedStd.ofNat]
  exact AlmostEq.refl _
lemma natCast (n : ℕ) : HasSt (↑n : K) (↑n) := by
  rw [HasSt, EmbedStd.natCast]
  exact AlmostEq.refl _
lemma intCast (n : ℤ) : HasSt (↑n : K) (↑n) := by
  rw [HasSt, EmbedStd.intCast]
  exact AlmostEq.refl _
lemma ratCast (n : ℚ) : HasSt (↑n : K) (↑n) := by
  rw [HasSt, EmbedStd.ratCast]
  exact AlmostEq.refl _
lemma neg (h : HasSt x a) : HasSt (-x) (-a) := by
  rw [HasSt, EmbedStd.neg]
  exact AlmostEq.neg h
lemma abs (h : HasSt x a) : HasSt (|x|) (|a|) := by
  rw [HasSt, EmbedStd.abs]
  exact AlmostEq.abs h
lemma add (h : HasSt x a) (k : HasSt y b) : HasSt (x+y) (a+b) := by
  rw [HasSt, EmbedStd.add]
  exact AlmostEq.add h k
lemma mul (h : HasSt x a) (k : HasSt y b) : HasSt (x*y) (a*b) := by
  rw [HasSt, EmbedStd.mul]
  exact AlmostEq.mul h k h.bdd k.bdd
lemma sub (h : HasSt x a) (k : HasSt y b) : HasSt (x-y) (a-b) := by
  rw [HasSt, EmbedStd.sub]
  exact AlmostEq.sub h k
lemma pow (h : HasSt x a) (n : ℕ) : HasSt (x^n) (a^n) := by
  rw [HasSt, EmbedStd.pow]
  exact AlmostEq.pow h h.bdd n
lemma min (h : HasSt x a) (k : HasSt y b) : HasSt (min x y) (min a b) := by
  rw [HasSt, EmbedStd.min]
  exact AlmostEq.min h k
lemma max (h : HasSt x a) (k : HasSt y b) : HasSt (max x y) (max a b) := by
  rw [HasSt, EmbedStd.max]
  exact AlmostEq.max h k

lemma inv (h : HasSt x a) (ha : a ≠ 0) : HasSt x⁻¹ a⁻¹ := by
  have h1 : Grow 2 1 x := by
    by_contra e
    apply ha
    apply (h.eq (zero (K:=K))).mpr
    simpa only [AlmostEq, Much, sub_zero] using e
  have h2 := (EmbedStd.estimates (K:=K) a).2.resolve_left fun e =>
    ha ((EmbedStd.eq (K:=K) a 0).mp (e.trans EmbedStd.zero.symm))
  rw [HasSt, EmbedStd.inv]
  exact AlmostEq.inv h h1 h2

lemma div (h : HasSt x a) (k : HasSt y b) (hb : b ≠ 0) : HasSt (x/y) (a/b) := by
  simp_rw [div_eq_mul_inv]
  exact h.mul (k.inv hb)

lemma val {g : Scale} {z : g.R} : HasSt z.val a ↔ HasSt z a := Iff.rfl

end HasSt

theorem sts_val {g : Scale} (z : g.R) : sts z.val = sts z := rfl

end Conjectures.Bsd.ShaAvArenaV2.NSA
