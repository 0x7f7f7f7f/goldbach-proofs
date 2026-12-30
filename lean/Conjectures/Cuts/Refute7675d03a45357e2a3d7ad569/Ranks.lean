import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Base

/-!
Each slope of a tent is recorded by a sparse arithmetic progression.
Choosing the lengths to be exact multiples of the periods ensures that
the cumulative discrepancy outside every tent is zero.
-/

namespace GS03
noncomputable section
open Finset TH TH.SeedAux GS03Support
open scoped Classical

def mark (p x : ℕ) : ℝ := if p ∣ x+2 then 1 else 0

def rank (p x : ℕ) : ℝ := ↑((x+2)/p)

def bandSeq (p u v x : ℕ) : ℝ := if u < x ∧ x ≤ v then mark p x else 0

def record (p : ℕ) (b : Pulse) : Seq :=
  bandSeq p (b.c-b.w) b.c - bandSeq p b.c (b.c+b.w)

variable {p t q u v x : ℕ} {b : Pulse}

lemma mark_mass (p x : ℕ) : mass (mark p) x = rank p x - rank p 0 := by
  induction x with
  | zero => simp [mass]
  | succ x ih =>
    rw [mass_step,ih]
    unfold rank mark
    rw [show x+1+2=x+2+1 by omega,Nat.succ_div (a := x+2) (b := p),Nat.cast_add]
    split <;> norm_num <;> ring

lemma band_mass (p x : ℕ) (huv : u ≤ v) :
    mass (bandSeq p u v) x = rank p (min x v) - rank p (min x u) := by
  have he : (Icc 1 x).filter (fun i => u < i ∧ i ≤ v) = Ioc (min x u) (min x v) := by
    ext i; simp only [mem_filter,mem_Icc,mem_Ioc]; omega
  unfold mass bandSeq
  rw [← sum_filter,he,tail_mass _ (by omega),mark_mass,mark_mass]
  ring

lemma rank_period (hp : 0 < p) (x t : ℕ) :
    rank p (x+p*t) = rank p x + t := by
  unfold rank
  rw [show x+p*t+2=x+2+p*t by omega,Nat.add_mul_div_left _ _ hp,Nat.cast_add]

lemma ranks_error (hp : 0 < p) (x y : ℕ) :
    |(p:ℝ)*(rank p x - rank p y) - ((x:ℝ)-y)| ≤ p := by
  have h (z : ℕ) : (p:ℝ)*rank p z ≤ (z:ℝ)+2 ∧
      (z:ℝ)+2 ≤ (p:ℝ)*rank p z + p := by
    unfold rank
    constructor
    · exact_mod_cast Nat.mul_div_le (z+2) p
    · exact_mod_cast (show z+2 ≤ p*((z+2)/p) + p from
        (Nat.lt_mul_div_succ (z+2) hp).le.trans_eq (by ring))
  rw [abs_le]; constructor <;> linarith only [h x,h y]

lemma mark_card (hp : 0 < p) (u v : ℕ) (hu : u ≤ v) (hv : v ≤ u+p*t) :
    ((Ioc u v).filter (fun i => p ∣ i+2)).card ≤ t := by
  have he : ((((Ioc u v).filter fun i => p ∣ i+2).card : ℕ) : ℝ) =
      rank p v - rank p u := by
    rw [← sum_boole]
    change (∑ i ∈ Ioc u v, mark p i) = _
    rw [tail_mass _ hu,mark_mass,mark_mass]
    ring
  have hh : rank p v ≤ rank p (u+p*t) :=
    Nat.cast_le.mpr (Nat.div_le_div_right (by omega : v+2 ≤ u+p*t+2))
  rw [rank_period hp] at hh
  exact (Nat.cast_le (α := ℝ)).mp (he.le.trans (by linarith only [hh]))

lemma record_mass (b : Pulse) (p x : ℕ) :
    mass (record p b) x =
    rank p (min x b.c) - rank p (min x (b.c-b.w)) -
      (rank p (min x (b.c+b.w)) - rank p (min x b.c)) := by
  rw [record,mass_sub,band_mass _ _ (by omega),band_mass _ _ (by omega)]

lemma record_bal (hp : 0 < p) (hw : b.w = p*t) (hc : b.w ≤ b.c)
    (hx : b.c + b.w ≤ x) : mass (record p b) x = 0 := by
  have he : rank p b.c = rank p (b.c-b.w) + t := by
    have h := rank_period hp (b.c-b.w) t
    rwa [show b.c-b.w+p*t=b.c by omega] at h
  rw [record_mass,min_eq_right (by omega),min_eq_right (by omega),
    min_eq_right hx,hw,rank_period hp,← hw,he]
  ring

lemma record_live_mass (hp : 0 < p) (hw : b.w = p*t) (hc : b.w ≤ b.c)
    (hx : mass (record p b) x ≠ 0) : live b x := by
  by_contra hn
  unfold live at hn
  by_cases h : b.c + b.w ≤ x
  · exact hx (record_bal hp hw hc h)
  · apply hx
    rw [record_mass,min_eq_left (by omega),min_eq_left (by omega),min_eq_left (by omega)]
    ring

lemma record_live (hx : record p b x ≠ 0) : live b x ∧ p ∣ x+2 := by
  simp only [record,Pi.sub_apply,bandSeq,mark] at hx
  unfold live
  split_ifs at hx <;> first | omega | (simp at hx)

lemma record_dig (p x : ℕ) (b : Pulse) : Dig (record p b x) := by
  simp only [record,Pi.sub_apply,bandSeq,mark]
  split_ifs <;> norm_num [Dig]

private lemma rank_shape (hp : 0 < p) (hc : b.w ≤ b.c) (x : ℕ) :
    |(p:ℝ)*mass (record p b) x - ((b.w - Nat.dist b.c x : ℕ):ℝ)| ≤ 2*p := by
  have he : ((b.w - Nat.dist b.c x : ℕ):ℝ) =
      (((min x b.c - min x (b.c-b.w) : ℕ):ℝ) -
        ((min x (b.c+b.w) - min x b.c : ℕ):ℝ)) := by
    rw [← Nat.cast_sub (by omega : min x (b.c+b.w) - min x b.c ≤ min x b.c - min x (b.c-b.w))]
    congr 1
    unfold Nat.dist
    omega
  rw [he,Nat.cast_sub (by omega),Nat.cast_sub (by omega),record_mass]
  have h₁ := abs_le.mp (ranks_error hp (min x b.c) (min x (b.c-b.w)))
  have h₂ := abs_le.mp (ranks_error hp (min x (b.c+b.w)) (min x b.c))
  rw [abs_le]; constructor <;> linarith only [h₁,h₂]

lemma record_close (hp : 0 < p) (hc : b.w ≤ b.c) (hw : b.w = p*t)
    (h : (q:ℝ)*t ≤ b.a*b.w) (h' : b.a*b.w ≤ (q:ℝ)*(t+1)) (htp : 0 < t)
    (x : ℕ) : |(q:ℝ)*mass (record p b) x - ht b x| ≤ 3*q := by
  let r : ℝ := ((b.w - Nat.dist b.c x : ℕ):ℝ)
  let a : ℝ := (p:ℝ)*b.a-q
  have he : a*t = b.a*b.w - (q:ℝ)*t := by unfold a; rw [hw,Nat.cast_mul]; ring
  have h₀ : 0 ≤ a := nonneg_of_mul_nonneg_left (by rw [he]; exact sub_nonneg.mpr h) (by positivity : (0:ℝ)<t)
  have hr : r ≤ (p:ℝ)*t := by
    rw [← Nat.cast_mul,← hw]
    exact Nat.cast_le.mpr (Nat.sub_le _ _)
  have h₁ : a*r ≤ (p:ℝ)*q := by
    refine (mul_le_mul_of_nonneg_left hr h₀).trans ?_
    rw [mul_left_comm,he]
    exact mul_le_mul_of_nonneg_left (by linarith only [h']) (by positivity)
  have h₂ := mul_nonneg h₀ (show 0 ≤ r by unfold r; positivity)
  have h₃ := abs_le.mp (rank_shape hp hc x)
  change |(q:ℝ)*mass (record p b) x - b.a*r| ≤ _
  have h₄ := mul_le_mul_of_nonneg_right h₃.1 (Nat.cast_nonneg (α := ℝ) q)
  have h₅ := mul_le_mul_of_nonneg_right h₃.2 (Nat.cast_nonneg (α := ℝ) q)
  unfold r a at *
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<p)
  rw [← abs_of_pos (by positivity : (0:ℝ)<p),← abs_mul,abs_of_pos (by positivity : (0:ℝ)<p),abs_le]
  constructor <;> linarith only [h₁,h₂,h₄,h₅,mul_nonneg
    (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) q)]

end
end GS03
