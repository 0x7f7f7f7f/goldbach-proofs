import Mathlib

open Finset
namespace Fork
noncomputable section
open scoped Classical
universe u v
abbrev Pt := ULift.{u} (Set.Icc (0:ℝ) 1 × Bool)
def x (A : Pt) : ℝ := A.down.1.val
def high (A : Pt) : Prop := A.down.2 = true
def O : Pt := ⟨⟨⟨0, by simp⟩,true⟩⟩
def I : Pt := ⟨⟨⟨1, by simp⟩,true⟩⟩
def V : Set Pt := {O,I}
def step (A C : Pt.{u}) (t : ℝ) : Pt.{u} := by
  classical
  exact if l : 0 < t then
    if r : t < 1 then
      ⟨⟨⟨(1-t)*x A+t*x C,by
        have a : 0 ≤ x A ∧ x A ≤ 1 := A.down.1.property
        have c : 0 ≤ x C ∧ x C ≤ 1 := C.down.1.property
        exact ⟨by nlinarith,by nlinarith⟩⟩,decide (high A ∧ high C ∧ t ≤ 1/4)⟩⟩
    else C
  else A
def r (A C : Pt.{u}) : ℝ := |x C-x A|
def vec (B Y : Pt.{u}) : Fin 2 → ℝ := by
  classical
  exact if high Y then ![3/5*r B Y,4/5*r B Y] else ![r B Y,0]
def sq (B Y : Pt.{u}) := ∑ i,vec B Y i^2
def phi (z : ℝ) :=
  let k : ℤ := ⌊((1:ℕ) : ℝ) * z⌋
  let t := ((1:ℕ) : ℝ) * z - (k : ℝ)
  ((1-t) * (k : ℝ)^2 + t * ((k : ℝ)+1)^2) / (((1:ℕ) : ℝ))^2
def h (B Y : Pt.{u}) := ∑ i,phi (vec B Y i)

lemma xp (A C : Pt.{u}) (t : ℝ) (tl : 0 ≤ t) (tr : t ≤ 1) :
    x (step A C t) = (1-t)*x A + t*x C := by
  rcases tl.eq_or_lt with e|l
  · subst t; simp [step]
  rcases tr.eq_or_lt with e|u
  · subst t; simp [step]
  simp only [step,dite_eq_left l,dite_eq_left u]
  rfl
lemma rh (A : Pt.{u}) (a : A ∈ V) : high A := by
  rcases (show A = O ∨ A = I from a) with rfl|rfl <;> rfl
lemma aff (B A C : Pt.{u}) (b : B ∈ V) (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) :
    r B (step A C t) = (1-t)*r B A + t*r B C := by
  have a : 0 ≤ x A ∧ x A ≤ 1 := A.down.1.property
  have c : 0 ≤ x C ∧ x C ≤ 1 := C.down.1.property
  have z : 0 ≤ x (step A C t) ∧ x (step A C t) ≤ 1 := (step A C t).down.1.property
  rcases (show B = O ∨ B = I from b) with rfl|rfl
  · unfold r
    rw [show x (O : Pt.{u}) = 0 from rfl,sub_zero,sub_zero,sub_zero,abs_of_nonneg z.1,
      abs_of_nonneg a.1,abs_of_nonneg c.1,xp A C t l u]
  · unfold r
    rw [show x (I : Pt.{u}) = 1 from rfl,abs_of_nonpos (sub_nonpos.mpr z.2),
      abs_of_nonpos (sub_nonpos.mpr a.2),abs_of_nonpos (sub_nonpos.mpr c.2), xp A C t l u]
    ring
lemma sqx (B Y : Pt.{u}) : sq B Y = (x Y-x B)^2 := by
  unfold sq vec
  split <;> simp [Fin.sum_univ_two,r,mul_pow,sq_abs] <;> ring
lemma ph (y : ℝ) (l : 0 ≤ y) (u : y ≤ 1) : phi y = y := by
  rcases u.eq_or_lt with e|s
  · subst y; norm_num [phi]
  simp [phi,Int.floor_eq_zero_iff.mpr ⟨l,s⟩]
lemma ht (B Y : Pt.{u}) : h B Y = if high Y then 7/5*r B Y else r B Y := by
  classical
  have y : 0 ≤ x Y ∧ x Y ≤ 1 := Y.down.1.property
  have b : 0 ≤ x B ∧ x B ≤ 1 := B.down.1.property
  have l : 0 ≤ r B Y := abs_nonneg _
  have u : r B Y ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases p : high Y
  · simp only [h,vec,ite_eq_left p,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one]
    rw [ph _ (by linarith) (by linarith),ph _ (by linarith) (by linarith)]
    ring
  · simp only [h,vec,ite_eq_right p,Fin.sum_univ_two,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one]
    rw [ph _ l u,ph _ le_rfl zero_le_one,add_zero]
lemma cv (B A C : Pt.{u}) (b : B ∈ V) (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1) :
    h B (step A C t) ≤ (1-t)*h B A + t*h B C := by
  rcases l.eq_or_lt with e|tl
  · subst t; simp [step]
  rcases u.eq_or_lt with e|tr
  · subst t; simp [step]
  rw [ht,ht,ht,aff B A C b t l u]
  split
  next he =>
    have s : high A ∧ high C ∧ t ≤ 1/4 := by simpa [high,step,tl,tr] using he
    rw [ite_eq_left s.1,ite_eq_left s.2.1]
    exact le_of_eq (by ring)
  next =>
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr u)
      split <;> linarith [show 0 ≤ r B A from abs_nonneg _]
    · apply mul_le_mul_of_nonneg_left _ l
      split <;> linarith [show 0 ≤ r B C from abs_nonneg _]

lemma early (B Y W : Pt.{u}) (b : B ∈ V) (y : Y ∈ V) (w : W ∈ V)
    (t : ℝ) (l : 0 ≤ t) (u : t ≤ 1/4) :
    h B (step Y W t) = (1-t)*h B Y + t*h B W := by
  have e := rh Y y
  have f := rh W w
  have s : high (step Y W t) := by
    rcases l.eq_or_lt with eq|tl
    · subst t; simpa [step] using e
    have tr : t < 1 := by linarith
    simpa [step,tl,tr,high] using (show high Y ∧ high W ∧ t ≤ 1/4 from ⟨e,f,u⟩)
  rw [ht,ht,ht,ite_eq_left s,ite_eq_left e,ite_eq_left f,aff B Y W b t l (by linarith)]
  ring
abbrev R := ULift.{v} Unit → ℝ
def p (A : Pt.{u}) : R.{v} := if A = I then 1 else 0
def P (B _ : Pt.{u}) : R.{v} := if B = O then 0 else 1

lemma mix (B Y W : Pt.{u}) (b : B ∈ V) (y : Y ∈ V) (w : W ∈ V) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ F : Finset Pt.{u},
      (∀ Z ∈ F, Z ∈ V ∧ p.{u,v} Y * p Z * p W = p Y * p W) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ ε → ∃ c : Pt → ℝ,
        (∀ Z ∈ F, 0 ≤ c Z) ∧ F.sum c = 1 ∧
        h B (step Y W t) = F.sum (fun Z => c Z * h B Z)) := by
  refine ⟨1/4,by norm_num,by norm_num,{Y,W},?_,?_⟩
  · intro Z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨y,by unfold p; by_cases h : Z = I <;> simp [h]⟩
    · exact ⟨w,by rw [mul_assoc]; unfold p; by_cases h : Z = I <;> simp [h]⟩
  · intro t l u
    rw [early B Y W b y w t l u]
    by_cases q : Y = W
    · subst W
      refine ⟨fun _ => 1,by simp,by simp,?_⟩
      simp; ring
    · refine ⟨fun Z => if Z = Y then 1-t else t,?_,?_,?_⟩
      · intro Z hz; dsimp only; split <;> linarith
      · simp [q,Ne.symm q]
      · simp [q,Ne.symm q]
end
end Fork
open Fork
set_option maxHeartbeats 1200000 in

theorem Conjectures.Cuts.Refute8d96dfc0e01ea9b1c76a585f : ¬ (by
  classical
  exact (∀ (X R : Type*) [DecidableEq X] [Ring R] [StarRing R]
      (m D : ℕ), 0 < D →
    ∀ (V : Set X) (T : X ≃ X) (u : Rˣ)
      (a : X → X → Fin m → ℝ) (seg : X → X → ℝ → X)
      (p : X → R) (P : X → X → R),
    let φ : ℝ → ℝ := fun z =>
      let k : ℤ := Int.floor ((D : ℝ) * z)
      let r : ℝ := (D : ℝ) * z - (k : ℝ)
      ((1-r) * (k : ℝ)^2 + r * ((k : ℝ)+1)^2) / (D : ℝ)^2
    let δ : X → X → ℝ := fun B Y =>
      Finset.univ.sum (fun i : Fin m => (a B Y i)^2)
    let h : X → X → ℝ := fun B Y =>
      Finset.univ.sum (fun i : Fin m => φ (a B Y i))
    let E : ℝ := (m : ℝ) / (4 * (D : ℝ)^2)
    let q : X → X → R := fun B Y => p Y - p Y * P B Y
    (∀ A C, seg A C 0 = A ∧ seg A C 1 = C) →
    (∀ Y, T Y ∈ V ↔ Y ∈ V) →
    (∀ A C, δ A C = δ C A) →
    (∀ A, δ A A = 0) →
    (∀ A C, δ (T A) (T C) = δ A C) →
    (∀ B A C t, 0 ≤ t → t ≤ 1 →
      δ B (seg A C t) ≤ (1-t)*δ B A + t*δ B C - t*(1-t)*δ A C) →
    (∀ A B C D, δ A C + δ B D ≤ δ A B + δ B C + δ C D + δ D A) →
    (∀ B, B ∈ V → ∀ A C t, 0 ≤ t → t ≤ 1 →
      h B (seg A C t) ≤ (1-t)*h B A + t*h B C) →
    (∀ Y, Y ∈ V → p Y * p Y = p Y ∧ star (p Y) = p Y) →
    (∀ B Y, B ∈ V → Y ∈ V →
      P B Y * P B Y = P B Y ∧ star (P B Y) = P B Y ∧
      p Y * P B Y = P B Y * p Y) →
    star (u : R) = ((u⁻¹ : Rˣ) : R) →
    (∀ Y, Y ∈ V → p (T Y) = (u : R) * p Y * ((u⁻¹ : Rˣ) : R)) →
    (∀ B Y, B ∈ V → Y ∈ V → h (T B) (T Y) = h B Y) →
    (∀ B Y Z, B ∈ V → Y ∈ V → Z ∈ V → h B Z < h B Y → q B Y * p Z = 0) →
    (∀ B Y W, B ∈ V → Y ∈ V → W ∈ V →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ F : Finset X,
        (∀ Z ∈ F, Z ∈ V ∧ p Y * p Z * p W = p Y * p W) ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ ε → ∃ c : X → ℝ,
          (∀ Z ∈ F, 0 ≤ c Z) ∧ F.sum c = 1 ∧
          h B (seg Y W t) = F.sum (fun Z => c Z * h B Z))) →
    (∀ z : ℝ, 0 ≤ φ z - z^2 ∧ φ z - z^2 ≤ 1 / (4 * (D : ℝ)^2)) ∧
    (∀ B Y, 0 ≤ h B Y - δ B Y ∧ h B Y - δ B Y ≤ E) ∧
    (∀ B Y, B ∈ V → Y ∈ V → q B Y * (u : R) * q B Y ≠ 0 →
      q B Y * p (T Y) ≠ 0 ∧
      ((u : R) * q B Y * ((u⁻¹ : Rˣ) : R)) * p Y ≠ 0 ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → h B Y ≤ h B (seg Y (T Y) t)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → h (T B) (T Y) ≤ h (T B) (seg (T Y) Y t)) ∧
      δ Y (T Y) ≤ 2 * δ B (T B) + 16 * E))) := by
  classical
  intro all
  have result := all Pt R 2 1 (by decide) V (Equiv.refl _) 1 vec step p P
    (by intro A C; simp [step])
    (by simp)
    (by change ∀ A C, sq A C = sq C A; intro A C;rw [sqx,sqx];ring)
    (by change ∀ A, sq A A = 0; intro A;rw [sqx,sub_self,zero_pow (by decide : 2 ≠ 0)])
    (by intros; rfl)
    (by
      intro B A C t l u
      change sq B (step A C t) ≤ (1-t)*sq B A+t*sq B C-t*(1-t)*sq A C
      rw [sqx,sqx,sqx,sqx,xp A C t l u]
      exact le_of_eq (by ring))
    (by
      intro A B C D
      change sq A C + sq B D ≤ sq A B + sq B C + sq C D + sq D A
      simp only [sqx]
      nlinarith only [sq_nonneg (x A+x C-x B-x D)])
    (fun B b A C t l u => cv B A C b t l u)
    (by intro Y y; unfold p;split <;> simp)
    (by intro B Y b y; unfold P;split <;> simp)
    (by simp) (by simp) (by intros;rfl)
    (by
      intro B Y Z b y z lt
      change h B Z < h B Y at lt
      by_cases he : Y = I
      · by_cases ze : Z = I
        · rw [he,ze] at lt
          exact (lt_irrefl _ lt).elim
        · simp [p,ze]
      · simp [p,he])
    (fun B Y W b y w => mix B Y W b y w)
  have q := (result.2.2 O I (by left;rfl) (by right;rfl)
    (by simp [p,P])).2.2.1 (1/2) (by norm_num) (by norm_num)
  change h O I ≤ h O (step I I (1/2)) at q
  rw [ht,ht] at q
  norm_num [r,step,high,I,O,x] at q

