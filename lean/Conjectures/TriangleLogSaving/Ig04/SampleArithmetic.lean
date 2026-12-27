import Conjectures.TriangleLogSaving.Ig04.SampleWeighted

noncomputable section
namespace Ig04Core.Sample
open Shape Weave Finset IntegerGenerator
open scoped Classical

def pay (N p : ℕ) := (Nat.log p N:ℝ) * Real.log p
def rich (s : Finset ℕ) (N : ℕ) := ∑ p ∈ s.filter (· ≤ N), pay N p
def signAt (b : Bool) (p : ℕ) : ℝ := if b ∧ p.Prime then -1 else 1
def rowSign (b : Bool) (j : ℕ) := if b then (-1:ℝ)^(j+1) else 1
def book (R : ℕ → Bool) (N : ℕ) (b : Bool) :=
  if b then ∑ n ∈ Icc 1 N, Swing.move R n else Swing.mass R N
def rows (E : ℕ → Finset ℕ) (N : ℕ) (b : Bool) :=
  ∑ j ∈ Icc 1 N, rowSign b j * rich (E j) N

variable {N K j p : ℕ} {s : Finset ℕ} {E : ℕ → Finset ℕ} {R : ℕ → Bool}

lemma signed_mark (b : Bool) (hp : mark j p) : signAt b p = rowSign b j := by
  obtain ⟨a,ha,_,rfl⟩ := hp
  cases b with
  | false => simp [signAt,rowSign]
  | true =>
    by_cases h : Odd j
    · have hn : ¬(2*a).Prime := Nat.not_prime_mul (by decide) ha.ne_one
      have he : Even (j+1) := h.add_one
      simp [signAt,rowSign,mount,tag,h,hn,he.neg_one_pow]
    · have ho : Odd (j+1) := (Nat.not_odd_iff_even.mp h).add_one
      simp [signAt,rowSign,mount,tag,h,ha,ho.neg_one_pow]

lemma pay_bounds (hp : 2 ≤ p) (hpN : p ≤ N) :
    Real.log p ≤ pay N p ∧ pay N p ≤ Real.log N := by
  have h0 : (1:ℝ) ≤ (Nat.log p N:ℝ) := by
    exact_mod_cast (Nat.le_log_of_pow_le hp (by simpa using hpN : p^1 ≤ N) : 1 ≤ Nat.log p N)
  refine ⟨le_mul_of_one_le_left (Real.log_natCast_nonneg _) h0,?_⟩
  have h := log_mono_nat (Nat.pow_log_le_self p (show N ≠ 0 by omega))
  rwa [Nat.cast_pow,Real.log_pow] at h

lemma book_eq (R : ℕ → Bool) (N : ℕ) (b : Bool) :
    book R N b = ∑ p ∈ Icc 2 N, (if R p then (1:ℝ) else 0) * (signAt b p * pay N p) := by
  have he : ∑ n ∈ Icc 1 N, Swing.move R n =
      2 * Swing.mass (Swing.added R) N - Swing.mass R N := by
    simp only [Swing.mass,Swing.move,sum_sub_distrib,mul_sum]
  cases b
  · simp only [book,Bool.false_eq_true,↓reduceIte,Swing.mass_eq,sectionAt,sum_filter]
    exact sum_congr rfl fun p _ => by cases h : R p <;> simp [h,signAt,pay]
  · simp only [book,↓reduceIte,he,Swing.mass_eq,sectionAt,sum_filter,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime <;> cases h : R p <;> simp [h,hp,Swing.added,signAt,pay] <;> ring

lemma rows_eq (N : ℕ) (b : Bool) (hE : ∀ j ∈ Icc 1 N, E j ⊆ yard K j) :
    rows E N b = ∑ p ∈ Icc 2 N, multiplicity E N p * (signAt b p * pay N p) := by
  unfold rows multiplicity
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm (s:=Icc 2 N)]
  refine sum_congr rfl fun j hj => ?_
  have he : (Icc 2 N).filter (· ∈ E j) = (E j).filter (· ≤ N) := by
    ext p
    simp only [mem_filter,mem_Icc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(in_yard.mp (hE j hj h.1)).2.two,h.2⟩,h.1⟩⟩
  rw [←sum_filter,he,rich,mul_sum]
  exact sum_congr rfl fun p hp => by
    rw [signed_mark b (in_yard.mp (hE j hj (mem_filter.mp hp).1)).2]

lemma nudge_cost (hp : 2 ≤ p) (hpN : p ≤ N) (b : Bool) (u : ℝ) :
    |u * (signAt b p * pay N p)| ≤
      Real.exp (0.40 * Real.log N) * Real.log N * (light p * |u|) := by
  have ⟨hl,hu⟩ := pay_bounds hp hpN
  have hs : |signAt b p| = 1 := by unfold signAt; split <;> norm_num
  rw [abs_mul,abs_mul,hs,one_mul,abs_of_nonneg ((Real.log_natCast_nonneg _).trans hl)]
  refine (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans ?_
  have hm : 1 ≤ Real.exp (0.40 * Real.log N) * light p := by
    rw [light,←Real.exp_add,Real.one_le_exp_iff]
    linarith only [log_mono_nat hpN]
  exact (le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg N)) hm).trans
    (le_of_eq (by ring))

lemma nudge_total {B : ℝ} (b : Bool) (hE : ∀ j ∈ Icc 1 N, E j ⊆ yard K j)
    (hc : ∑ n ∈ Icc 2 N, light n * |(if R n then (1:ℝ) else 0)-multiplicity E N n| ≤ B) :
    |book R N b - rows E N b| ≤ Real.exp (0.40 * Real.log N) * Real.log N * B := by
  rw [book_eq,rows_eq _ _ hE,←sum_sub_distrib]
  have hY := Real.log_natCast_nonneg N
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (show 0 ≤ Real.exp (0.40*Real.log N) * Real.log N
    by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [←sub_mul]
  exact nudge_cost (mem_Icc.mp hp).1 (mem_Icc.mp hp).2 b _

lemma logMass_eq (hs : s ⊆ yard K j) (N : ℕ) :
    logMass s (Real.log N) = ∑ p ∈ s.filter (· ≤ N), Real.log p := by
  rw [sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have hp2 := (in_yard.mp (hs hp)).2.two
  have hn : Real.log p ≤ Real.log N ↔ p ≤ N := by
    by_cases h : N = 0
    · have hpos := Real.log_pos (show (1:ℝ) < p by exact_mod_cast (show 1 < p from hp2))
      simp [h,not_le.mpr hpos,show p ≠ 0 by omega]
    exact (Real.log_le_log_iff (by positivity : (0:ℝ)<p) (by positivity : (0:ℝ)<N)).trans Nat.cast_le
  simp only [hn]

lemma total_card (hK : Strong K) (hj : 1 ≤ j)
    (hs : ∀ t, ‖(∑ p ∈ s, atom (Real.log p) t) - layer K j t‖ ≤
      Real.exp (0.26 * ledge K j) * growth t) :
    (s.card:ℝ) ≤ 2 * Real.exp (0.51 * ledge K j) := by
  have hl : 0 ≤ ledge K j := by linarith only [hK.long hj]
  have hm : amp K j ≤ Real.exp (0.51 * ledge K j) := by
    rw [amp,Real.exp_le_exp]
    unfold chip; linarith only [hl]
  have ht := hs 0
  simp only [atom,Quarter.osc,zero_mul,Complex.ofReal_zero,Complex.exp_zero,sum_const,
    nsmul_eq_mul,mul_one,growth,abs_zero,add_zero,Real.log_one] at ht
  have h1 : ‖(s.card:ℂ) - layer K j 0‖ ≤ Real.exp (0.51 * ledge K j) :=
    ht.trans (Real.exp_le_exp.mpr (by linarith only [hl]))
  have h2 := (smooth_upper (hK.layer_smooth hj) 0).trans hm
  have h3 := norm_sub_le ((s.card:ℂ) - layer K j 0) (-layer K j 0)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg,Complex.norm_natCast] at h3
  linarith only [h1,h2,h3]

lemma powers_gap (hK : Strong K) (hj : 1 ≤ j) (he : s ⊆ yard K j)
    (hs : ∀ t, ‖(∑ p ∈ s, atom (Real.log p) t) - layer K j t‖ ≤
      Real.exp (0.26 * ledge K j) * growth t) (N : ℕ) :
    |rich s N - logMass s (Real.log N)| ≤ 2 * Real.log N * Real.exp (0.27 * Real.log N) := by
  have hY := Real.log_natCast_nonneg N
  rw [logMass_eq he,rich,←sum_sub_distrib]
  by_cases hl : 2 * ledge K j ≤ Real.log N
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ s.filter (· ≤ N), Real.log N := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨hp,hpN⟩ := mem_filter.mp hp
        obtain ⟨ha,hb⟩ := pay_bounds (in_yard.mp (he hp)).2.two hpN
        rw [abs_of_nonneg (sub_nonneg.mpr ha)]
        exact (sub_le_self _ (Real.log_natCast_nonneg _)).trans hb
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have hh := ((Nat.cast_le.mpr (card_filter_le s (· ≤ N))).trans (total_card hK hj hs)).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (show 0.51 * ledge K j ≤ 0.27*Real.log N by linarith only [hl,hY]))
            (by norm_num : (0:ℝ) ≤ 2))
        exact (mul_le_mul_of_nonneg_right hh hY).trans (le_of_eq (by ring))
  · have hz (p : ℕ) (hp : p ∈ s.filter (· ≤ N)) : pay N p - Real.log p = 0 := by
      obtain ⟨hp,hpN⟩ := mem_filter.mp hp
      have hz := in_yard.mp (he hp)
      have hp2 := hz.2.two
      have hle : 1 ≤ Nat.log p N := Nat.le_log_of_pow_le hp2 (by simpa using hpN)
      have hlt : Nat.log p N < 2 := by
        refine (Nat.log_lt_iff_lt_pow hp2 (by omega : N ≠ 0)).mpr ?_
        by_contra! hpow
        have ht := log_mono_nat hpow
        rw [Nat.cast_pow,Real.log_pow] at ht
        norm_num at ht
        exact hl (by linarith only [ht,(zone_log hz.1).1])
      simp [pay,show Nat.log p N = 1 by omega]
    rw [sum_eq_zero hz,abs_zero]
    positivity

end Ig04Core.Sample
