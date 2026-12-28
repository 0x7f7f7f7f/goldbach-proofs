import Conjectures.Goldbach.Ogp01Rms.Book002Engine
import Conjectures.Goldbach.Ogp01Rms.Book003Local
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01RmsProof

-- Rms.Fourier
section
noncomputable section
open Finset Filter OGP.Grid OGP.Model
open scoped Real ComplexConjugate Classical
namespace GLPrime.Circle
variable {S T V : Finset ℕ} {u v f g Y : ℕ → ℂ} {h p n M : ℕ} {x : ℝ}
def wave (S : Finset ℕ) (f : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ S, f n * tone n x
def grid (M r : ℕ) : ℝ := r/(M:ℝ)
lemma orth (hm : 0 < M) (hn : n < M) (hh : h < M) :
    (∑ r ∈ range M, tone n (grid M r) * conj (tone h (grid M r))) =
      if h = n then (M:ℂ) else 0 := by
  simp only [grid,tone_rat,← DeltaShift.phase_neg,← DeltaShift.phase_add,
    ← sub_eq_add_neg,← sub_mul]
  rw [DeltaShift.orthogonality hm]
  simp only [diff_range hh hn]
lemma recover (hm : 0 < M) (hs : S ⊆ range M) (hh : h ∈ S) (f : ℕ → ℂ) :
    (∑ r ∈ range M, wave S f (grid M r) * conj (tone h (grid M r))) =
      (M:ℂ)*f h := by
  simp only [wave,sum_mul,mul_assoc]
  rw [sum_comm]
  have h₁ : h < M := mem_range.mp (hs hh)
  calc
    _ = ∑ n ∈ S, if h = n then (M:ℂ)*f n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← mul_sum,orth hm (mem_range.mp (hs hn)) h₁]
      split <;> simp [mul_comm]
    _ = _ := sum_ite_eq_of_mem S h _ hh
lemma pairing (M : ℕ) (S : Finset ℕ) (Y f : ℕ → ℂ)
    (hc : ∀ h ∈ S, (∑ r ∈ range M, Y r * conj (tone h (grid M r))) = (M:ℂ) * f h) :
    (∑ r ∈ range M, Y r * conj (wave S f (grid M r))) =
    ((M:ℝ) * ∑ h ∈ S, ‖f h‖^2 : ℝ) := by
  simp only [wave,map_sum,map_mul,mul_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h hh => ?_
  simp_rw [mul_left_comm (Y _) (conj (f h))]
  rw [← mul_sum,hc h hh,Complex.sq_norm,← Complex.mul_conj]
  ring
lemma parseval (hm : 0 < M) (hs : S ⊆ range M) (f : ℕ → ℂ) :
    (∑ r ∈ range M, ‖wave S f (grid M r)‖^2) =
      M * ∑ n ∈ S, ‖f n‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  conv_lhs => simp only [Complex.sq_norm,← Complex.mul_conj]
  exact pairing M S (fun r => wave S f (grid M r)) f fun _ hh => recover hm hs hh f
lemma bessel (hm : 0 < M) (hs : S ⊆ range M) (Y f : ℕ → ℂ)
    (hc : ∀ h ∈ S, (∑ r ∈ range M, Y r * conj (tone h (grid M r))) = (M:ℂ) * f h) :
    (M:ℝ) * (∑ h ∈ S, ‖f h‖^2) ≤ ∑ r ∈ range M, ‖Y r‖^2 := by
  have he := pairing M S Y f hc
  have h₁ := norm_sum_le (range M) fun r => Y r * conj (wave S f (grid M r))
  have hz : (0:ℝ) ≤ M * ∑ h ∈ S, ‖f h‖^2 := by positivity
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz] at h₁
  have h₂ : (∑ r ∈ range M, ‖Y r * conj (wave S f (grid M r))‖) ≤
      (∑ r ∈ range M, ‖Y r‖^2)/2 + (∑ r ∈ range M, ‖wave S f (grid M r)‖^2)/2 := by
    rw [sum_div,sum_div,← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [norm_mul,Complex.norm_conj]
    nlinarith only [sq_nonneg (‖Y r‖-‖wave S f (grid M r)‖)]
  rw [parseval hm hs] at h₂
  linarith only [h₁,h₂]
lemma tone_plus (i j : ℕ) (x : ℝ) : tone (i+j) x = tone i x * tone j x := by
  rw [← tone_pow x (i+j),pow_add,tone_pow,tone_pow]
def correlation (S : Finset ℕ) (f g : ℕ → ℂ) (h : ℕ) := ∑ p ∈ S, f p * g (p+h)
lemma extract (hm : 0 < M) (ht : T ⊆ range M) (hx : ∀ p ∈ S, p+h ∈ T) (f g : ℕ → ℂ) :
    (∑ r ∈ range M, wave S f (-grid M r) * wave T g (grid M r) * conj (tone h (grid M r))) =
      (M:ℂ) * correlation S f g h := by
  unfold correlation
  have he (r : ℕ) : wave S f (-grid M r) * wave T g (grid M r) * conj (tone h (grid M r)) =
      ∑ p ∈ S, f p * (wave T g (grid M r) * conj (tone (p+h) (grid M r))) := by
    rw [wave,sum_mul,sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [tone_neg,tone_plus,map_mul]
    ring
  simp_rw [he]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sum,recover hm ht (hx p hp),mul_left_comm]
lemma convolution (hm : 0 < M) (ht : T ⊆ range M) (hv : V ⊆ range M)
    (hx : ∀ h ∈ V, ∀ p ∈ S, p+h ∈ T) (f g : ℕ → ℂ) :
    (M:ℝ) * (∑ h ∈ V, ‖correlation S f g h‖^2) ≤
    ∑ r ∈ range M, ‖wave S f (-grid M r) * wave T g (grid M r)‖^2 :=
  bessel hm hv _ _ fun _ hh => extract hm ht (hx _ hh) f g
lemma reverse_parseval (hm : 0 < M) (hs : S ⊆ range M) (f : ℕ → ℂ) :
    (∑ r ∈ range M, ‖wave S f (-grid M r)‖^2) = M * ∑ n ∈ S, ‖f n‖^2 := by
  have he (x : ℝ) : wave S f (-x) = conj (wave S (fun n => conj (f n)) x) := by
    simp [wave,map_sum,map_mul,tone_neg]
  simp_rw [he,Complex.norm_conj]
  rw [parseval hm hs]
  simp
theorem arcs (hm : 0 < M) (hs : S ⊆ range M) (ht : T ⊆ range M) (hv : V ⊆ range M)
    (hx : ∀ h ∈ V, ∀ p ∈ S, p+h ∈ T) (f g : ℕ → ℂ) {A B : ℝ}
    (hu : ∀ x : ℝ, ‖wave S f (-x)‖ ≤ A ∨ ‖wave T g x‖ ≤ B) :
    (∑ h ∈ V, ‖correlation S f g h‖^2) ≤
      A^2 * (∑ n ∈ T, ‖g n‖^2) + B^2 * (∑ p ∈ S, ‖f p‖^2) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm)
  refine (convolution hm ht hv hx f g).trans ?_
  rw [mul_add,mul_left_comm (M:ℝ) (A^2),mul_left_comm (M:ℝ) (B^2),
    ← parseval hm ht,← reverse_parseval hm hs,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  rw [norm_mul,mul_pow]
  rcases hu (grid M r) with h|h
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (sq_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
      (sq_nonneg _)).trans (le_add_of_nonneg_left (by positivity))
end GLPrime.Circle
end
end

-- Rms.Spacing
section
noncomputable section
open Finset Filter
open scoped Real Classical
namespace GLPrime.Circle
variable {p d e n : ℕ} {a b : ℤ} {α η X T : ℝ} {S : Finset ℕ}
def Major (X T α : ℝ) : Prop :=
  ∃ (q : ℕ) (a : ℤ), 0 < q ∧ (q:ℝ) ≤ T ∧ |α-(a:ℝ)/q| ≤ T^2/X
def Near (α η : ℝ) (d : ℕ) : Prop := ∃ a : ℤ, |d*α-a| ≤ η
lemma align (hp : 2*p*η < 1) (hd : d ≤ p) (he : e ≤ p)
    (ha : |d*α-a| ≤ η) (hb : |e*α-b| ≤ η) :
    (d:ℝ)*b = (e:ℝ)*a := by
  have hu : |(d:ℝ)*b-(e:ℝ)*a| < 1 := by
    rw [show (d:ℝ)*b-(e:ℝ)*a = e*(d*α-a)-d*(e*α-b) by ring]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) e),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    have x := mul_le_mul (Nat.cast_le.mpr he) ha (abs_nonneg _) (Nat.cast_nonneg p)
    have y := mul_le_mul (Nat.cast_le.mpr hd) hb (abs_nonneg _) (Nat.cast_nonneg p)
    linarith only [x,y,hp]
  have hv : |(d:ℤ)*b-(e:ℤ)*a| < 1 := by exact_mod_cast hu
  rw [abs_lt] at hv
  have hx : (d:ℤ)*b = (e:ℤ)*a := by omega
  exact_mod_cast hx
lemma major_of_gap (hX : 0 < X) (hT : 0 < T) (hp : 2*p*(T*p/X) < 1)
    (hn : n ≤ p) (hn₀ : 0 < n) (hn' : (p:ℝ) ≤ n*T) (hnr : Near α (T*p/X) n)
    (hd : d ≤ p) (he : e ≤ p) (hdr : Near α (T*p/X) d) (her : Near α (T*p/X) e)
    (hlt : d < e) (hw : (e:ℝ)-d ≤ T) : Major X T α := by
  obtain ⟨z,hz⟩ := hnr
  obtain ⟨a,ha⟩ := hdr
  obtain ⟨b,hb⟩ := her
  have h₁ := align hp hn hd hz ha
  have h₂ := align hp hn he hz hb
  have hq : (0:ℝ) < (e:ℝ)-d := sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have hr : ((b:ℝ)-a)/(e-d:ℝ) = (z:ℝ)/n := by
    rw [div_eq_div_iff hq.ne' (by positivity)]
    linarith only [h₁,h₂]
  refine ⟨e-d,b-a,by omega,by rwa [Nat.cast_sub hlt.le],?_⟩
  rw [Int.cast_sub,Nat.cast_sub hlt.le,hr,← mul_div_cancel_left₀ α
    (by positivity : (n:ℝ) ≠ 0),← sub_div,abs_div,abs_of_pos (Nat.cast_pos.mpr hn₀ : (0:ℝ)<n)]
  refine (div_le_div_of_nonneg_right hz (Nat.cast_nonneg n)).trans ?_
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hX.le
  exact (mul_le_mul_of_nonneg_left hn' hT.le).trans_eq (by ring)
lemma gap_card (hT : 0 < T) (hs : ∀ d ∈ S, d ≤ p)
    (hg : ∀ d ∈ S, ∀ e ∈ S, d < e → T < (e:ℝ)-d) :
    S.card ≤ ⌊p/T⌋₊+1 := by
  let f (d : ℕ) := ⌊d/T⌋₊
  rw [← card_range (⌊p/T⌋₊+1)]
  have ht (d) (hd : d ∈ S) (e) (he : e ∈ S) (hlt : d < e) : f d ≠ f e := by
    intro hf
    have ha := Nat.floor_le (show 0 ≤ (d:ℝ)/T by positivity)
    have hb := Nat.lt_floor_add_one ((e:ℝ)/T)
    change (f d:ℝ) ≤ d/T at ha
    change e/T < (f e:ℝ)+1 at hb
    rw [← hf] at hb
    rw [le_div_iff₀ hT] at ha
    rw [div_lt_iff₀ hT] at hb
    linarith only [ha,hb,hg d hd e he hlt]
  apply card_le_card_of_injOn f
  · intro d hd
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs d hd)) hT.le)))
  intro d hd e he heq
  rcases lt_trichotomy d e with h|h|h
  · exact (ht d hd e he h heq).elim
  · exact h
  exact (ht e he d hd h heq.symm).elim
lemma near_card (hX : 0 < X) (hT : 0 < T) (ht : T ≤ p) (hp : 2*p*(T*p/X) < 1)
    (hα : ¬Major X T α) (hs : ∀ d ∈ S, d ≤ p) (hc : ∀ d ∈ S, Near α (T*p/X) d) :
    (S.card:ℝ) ≤ 2*p/T := by
  have hh : S.card ≤ ⌊p/T⌋₊+1 := by
    by_cases h : ∃ n ∈ S, p/T ≤ (n:ℝ)
    · obtain ⟨n,hn,hb⟩ := h
      have hn₀ : 0 < n := Nat.cast_pos.mp ((div_pos (hT.trans_le ht) hT).trans_le hb)
      refine gap_card hT hs fun d hd e he hl => lt_of_not_ge fun hw => hα ?_
      exact major_of_gap hX hT hp (hs n hn) hn₀ ((div_le_iff₀ hT).mp hb)
        (hc n hn) (hs d hd) (hs e he) (hc d hd) (hc e he) hl hw
    rw [← card_range (⌊p/T⌋₊+1)]
    refine card_le_card fun n hn => mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor ?_))
    exact le_of_not_ge fun hx => h ⟨n,hn,hx⟩
  refine (Nat.cast_le.mpr hh).trans ?_
  rw [Nat.cast_add,Nat.cast_one,two_mul,add_div]
  exact add_le_add (Nat.floor_le (by positivity)) ((one_le_div hT).mpr ht)
end GLPrime.Circle
end
end

-- Rms.Rows
section
noncomputable section
open Finset Filter OGP.Grid OGP.Model MaassReduction
open scoped Real Classical ComplexConjugate
namespace GLPrime.Circle
variable {p r n M : ℕ} {x α η X T : ℝ}
def linear (M : ℕ) (x : ℝ) := ∑ m ∈ Icc 1 M, (m:ℂ) * tone m x
lemma linear_id (M : ℕ) (x : ℝ) :
    linear M x * (tone 1 x - 1) =
    (M:ℂ) * tone (M+1) x - ∑ m ∈ Icc 1 M, tone m x := by
  induction M with
  | zero => simp [linear]
  | succ M ih =>
    unfold linear at ih ⊢
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),add_mul,ih,
      tone_plus (M+1) 1 x,Nat.cast_succ]
    ring
lemma tone_sum (M : ℕ) (x : ℝ) : ‖∑ m ∈ Icc 1 M, tone m x‖ ≤ M := by
  refine (norm_sum_le _ _).trans ?_
  simp [tone_norm]
lemma linear_small (M : ℕ) (x : ℝ) : ‖linear M x‖ ≤ (M:ℝ)^2 := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (M:ℝ) ?_).trans_eq ?_)
  · intro n hn
    rw [norm_mul,Complex.norm_natCast,tone_norm,mul_one]
    exact Nat.cast_le.mpr (mem_Icc.mp hn).2
  · simp [nsmul_eq_mul,sq]
lemma away_chord (he : 0 < η) (h : ∀ a : ℤ, η < |x-a|) :
    2*η ≤ ‖tone 1 x - 1‖ := by
  have ht : |x - ⌊x⌋| ≤ 1-η := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le x))]
    have hz := h (⌊x⌋+1)
    rw [Int.cast_add,Int.cast_one,abs_of_neg (by linarith [Int.lt_floor_add_one x] :
      x - (↑⌊x⌋ + 1) < 0)] at hz
    linarith
  have hv := chord he (h ⌊x⌋).le ht
  rwa [sub_eq_add_neg x (↑⌊x⌋),← Int.cast_neg,tone_shift] at hv
lemma linear_far (M : ℕ) (he : 0 < η) (h : ∀ a : ℤ, η < |x-a|) :
    ‖linear M x‖ ≤ M/η := by
  have hu := mul_le_mul_of_nonneg_left (away_chord he h) (norm_nonneg (linear M x))
  rw [← norm_mul,linear_id] at hu
  have hh := hu.trans (norm_sub_le _ _)
  rw [norm_mul,Complex.norm_natCast,tone_norm,mul_one] at hh
  rw [le_div_iff₀ he]
  linarith only [hh,tone_sum M x]
def matrix (M : ℕ) (α : ℝ) := row (Icc 1 M) (fun n => tone n α)
lemma corr_flip (M : ℕ) (α : ℝ) (p r : ℕ) :
    ‖corr M (matrix M α) p r‖ = ‖corr M (matrix M α) r p‖ := by
  rw [← Complex.norm_conj (corr M _ p r)]
  unfold corr
  rw [map_sum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [map_mul,map_mul,starRingEnd_self_apply,Complex.conj_natCast]
  ring
lemma matrix_side (hp : 0 < p) (hr : 0 < r) (hrp : r ≤ p) (M : ℕ) (α : ℝ) :
    corr M (matrix M α) p r = linear (M/p) ((↑(p-r):ℝ)*α) := by
  have hs : Icc 1 (M/p) ⊆ Icc 1 M := Icc_subset_Icc_right (Nat.div_le_self _ _)
  unfold corr linear
  rw [← sum_subset hs (f:=fun m : ℕ => (m:ℂ)*matrix M α p m*conj (matrix M α r m)) (by
    intro m hm hv
    have hn : p*m ∉ Icc 1 M := fun h => hv (mem_Icc.mpr
      ⟨(mem_Icc.mp hm).1,(Nat.le_div_iff_mul_le hp).mpr ((mul_comm m p).le.trans (mem_Icc.mp h).2)⟩)
    simp [matrix,row,hn])]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
  have hu : p*m ≤ M := by rw [mul_comm];exact (Nat.le_div_iff_mul_le hp).mp h₂
  have hpm := mem_Icc.mpr (show 1 ≤ p*m ∧ p*m ≤ M from ⟨Nat.mul_pos hp h₁,hu⟩)
  have hrm := mem_Icc.mpr (show 1 ≤ r*m ∧ r*m ≤ M from ⟨Nat.mul_pos hr h₁,
    (Nat.mul_le_mul_right m hrp).trans hu⟩)
  rw [matrix,row,row,ite_eq_left hpm,ite_eq_left hrm,Nat.cast_sub hrp,sub_mul,
    tone_sub,tone_mul,tone_mul,mul_assoc]
lemma corr_bound (hp : 0 < p) (hr : 0 < r) (hrp : r ≤ p) (hX : 0 < X) (ht : 0 < T)
    (hM : (M:ℝ) ≤ 2*X) (α : ℝ) :
    ‖corr M (matrix M α) p r‖ ≤
      (if Near α (T*p/X) (p-r) then 4*X^2/(p:ℝ)^2 else 0) +
      2*X^2/((p:ℝ)^2*T) := by
  rw [matrix_side hp hr hrp]
  have hv := (Nat.cast_div_le (α:=ℝ) (m:=M) (n:=p)).trans
    (div_le_div_of_nonneg_right hM (Nat.cast_nonneg p))
  split
  · refine (linear_small _ _).trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hv 2).trans ?_)
    rw [div_pow,mul_pow,show (2:ℝ)^2=4 by norm_num]
    exact le_add_of_nonneg_right (by positivity)
  next h =>
    rw [zero_add]
    have hn : 0 < T*p/X := by positivity
    have he (a : ℤ) : T*p/X < |(↑(p-r):ℝ)*α - a| :=
      lt_of_not_ge fun hh => h ⟨a,hh⟩
    refine (linear_far _ hn he).trans ((div_le_div_of_nonneg_right hv hn.le).trans_eq ?_)
    field_simp
end GLPrime.Circle
end
end

-- Rms.Gram
section
noncomputable section
open Finset Filter OGP.Grid OGP.Model MaassReduction
open scoped Real Classical ComplexConjugate
open Real (log)
namespace GLPrime.Circle
variable {p r n M : ℕ} {x α η X T : ℝ} {Q : Finset ℕ} {g : ℕ → ℂ}
lemma near_row (hX : 0 < X) (hT : 0 < T) (ht : T ≤ p) (hp : 2*p*(T*p/X) < 1)
    (hα : ¬Major X T α) (Q : Finset ℕ) :
    (((Q.filter (· ≤ p)).filter (fun r => Near α (T*p/X) (p-r))).card:ℝ) ≤ 2*p/T := by
  let S := (Icc 0 p).filter (Near α (T*p/X))
  have hh : ((Q.filter (· ≤ p)).filter (fun r => Near α (T*p/X) (p-r))).card ≤ S.card := by
    apply card_le_card_of_injOn (fun r : ℕ => p-r)
    · intro r hr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,Nat.sub_le _ _⟩,(mem_filter.mp hr).2⟩
    intro r hr s hs h
    have h₁ := (mem_filter.mp (mem_filter.mp hr).1).2
    have h₂ := (mem_filter.mp (mem_filter.mp hs).1).2
    dsimp at h
    omega
  exact (Nat.cast_le.mpr hh).trans (near_card hX hT ht hp hα
    (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2) (fun _ h => (mem_filter.mp h).2))
lemma row_sum (hX : 0 < X) (hT : 0 < T) (ht : T ≤ p) (hp : 2*p*(T*p/X) < 1)
    (hα : ¬Major X T α) (hQ : ∀ r ∈ Q, 0 < r) (hM : (M:ℝ) ≤ 2*X) :
    (∑ r ∈ Q.filter (· ≤ p), ‖corr M (matrix M α) p r‖) ≤
      (10*X^2/T) * (1/p) := by
  have h₀ : 0 < p := Nat.cast_pos.mp (hT.trans_le ht)
  have hc : ((Q.filter (· ≤ p)).card:ℝ) ≤ p := by
    have hs : Q.filter (· ≤ p) ⊆ Icc 1 p := fun r hr =>
      mem_Icc.mpr ⟨hQ r (mem_filter.mp hr).1,(mem_filter.mp hr).2⟩
    exact Nat.cast_le.mpr (by simpa using card_le_card hs)
  refine (sum_le_sum fun r hr => corr_bound h₀ (hQ r (mem_filter.mp hr).1)
    (mem_filter.mp hr).2 hX hT hM α).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right (near_row hX hT ht hp hα Q) (by positivity))
    (mul_le_mul_of_nonneg_right hc (by positivity))).trans_eq ?_
  field_simp
  ring
lemma gram_triangle (Q : Finset ℕ) (M : ℕ) (α : ℝ) :
    gram Q M (matrix M α) ≤
      2 * ∑ p ∈ Q, ∑ r ∈ Q.filter (· ≤ p), ‖corr M (matrix M α) p r‖ := by
  let f (p r : ℕ) : ℝ := if r ≤ p then ‖corr M (matrix M α) p r‖ else 0
  have ht : (∑ p ∈ Q, ∑ r ∈ Q, f r p) = ∑ p ∈ Q, ∑ r ∈ Q, f p r := sum_comm
  simp_rw [sum_filter]
  change _ ≤ 2 * ∑ p ∈ Q, ∑ r ∈ Q, f p r
  rw [two_mul]
  conv_rhs => rhs; rw [← ht]
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  unfold f
  by_cases h : r ≤ p
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (by split <;> simp)
  rw [ite_eq_right h,ite_eq_left (le_of_not_ge h),zero_add,corr_flip]
lemma tau_one (n : ℕ) : MaassReduction.tau 1 n = 1 := by
  unfold MaassReduction.tau
  refine prod_eq_one fun p hp => prod_eq_one fun j _ => ?_
  rw [add_comm,div_self (by positivity)]
lemma gram_est (hX : 0 < X) (hT : 0 < T) (hα : ¬Major X T α)
    (hs : Q ⊆ Icc 1 M) (hp : ∀ p ∈ Q, T ≤ p ∧ 2*p*(T*p/X) < 1)
    (hM : (M:ℝ) ≤ 2*X) :
    gram Q M (matrix M α) ≤ 20 * X^2/T * harmonic M 1 := by
  have hQ : ∀ r ∈ Q, 0 < r := fun _ hr => (mem_Icc.mp (hs hr)).1
  have hw : (∑ p ∈ Q, 1/(p:ℝ)) ≤ harmonic M 1 := by
    simp only [MaassReduction.harmonic,tau_one,one_pow]
    exact sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
  refine (gram_triangle Q M α).trans ?_
  have hu := sum_le_sum fun p (he : p ∈ Q) =>
    row_sum hX hT (hp p he).1 (hp p he).2 hα hQ hM
  rw [← mul_sum] at hu
  refine (mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hw
    (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring
lemma B_tau (h : Bounded g) : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ MaassReduction.tau 1 n := by
  simpa only [tau_one] using h.1
lemma replace (h : Bounded g) (hQ : ∀ p ∈ Q, Nat.Prime p) :
    (∀ t, 1 ≤ t → clean Q t → mark Q g t = g t) ∧ (∀ t, 1 ≤ t → ‖mark Q g t‖ ≤ 1) := by
  simpa only [tau_one,one_mul] using replacement hQ (C:=1) le_rfl h.2 (B_tau h)
lemma mark_bound (h : Bounded g) (hQ : ∀ p ∈ Q, Nat.Prime p) (M : ℕ) (α : ℝ) :
    ‖wave (Icc 1 M) (mark Q g) α‖^2 ≤ harmonic M 1 * gram Q M (matrix M α) := by
  have hv := marked_bound 1 le_rfl 0 0 (M:=M) (S:=Icc 1 M) (fun n => tone n α)
    g (C:=1) le_rfl hQ (Subset.refl _) (B_tau h)
  have he (n : ℕ) : MaassReduction.ap 1 0 0 (fun n => tone n α) n = tone n α := by
    simp [MaassReduction.ap,Int.modEq_iff_dvd]
  simp only [he,Nat.cast_one,one_pow,one_mul] at hv
  have h₁ : 0 ≤ harmonic M 1 := sum_nonneg fun _ _ => by positivity
  have h₂ : 0 ≤ gram Q M (matrix M α) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) (mul_nonneg h₁ h₂)]
  simpa only [matrix,wave,mul_comm (mark Q g _) (tone _ _)] using hv
end GLPrime.Circle
end
end

-- Rms.Minor
section
noncomputable section
open Finset Filter OGP.Grid OGP.Model MaassReduction HolShift
open scoped Real Classical ComplexConjugate
open Real (exp log)
namespace GLPrime.Circle
variable {p M : ℕ} {α X T : ℝ} {g : ℕ → ℂ}
def cut (X : ℝ) := log X ^ (8:ℕ)
structure Large (X : ℝ) : Prop where
  base : 2 ≤ X
  height : 200 ≤ log X
  window : log X ^ (24:ℕ) ≤ floorW X
  wide : floorW X ≤ ceilingZ X
  gap : ceilingZ X ^ (4:ℕ) < X
lemma large : ∀ᶠ X : ℝ in atTop, Large X := by
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 200,
    center_grow.eventually_ge_atTop 24,Edge.large_z] with X hx hl hy hw
  change 24 ≤ log (log X) at hy
  have hx₀ : 0 < X := by linarith
  have hl₀ : 0 < log X := by linarith
  refine ⟨hx,hl,?_,hw,?_⟩
  · rw [← Real.rpow_natCast,Real.rpow_def_of_pos hl₀,floorW]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  · rw [ceilingZ,← Real.exp_nat_mul]
    refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) (Real.exp_log hx₀)
    rw [← mul_div_assoc,div_lt_iff₀ (sq_pos_of_pos (by linarith : 0 < log (log X)))]
    push_cast
    nlinarith only [mul_lt_mul_of_pos_left (by nlinarith only [hy] :
      4 < log (log X) ^ 2) hl₀]
namespace Large
lemma pos (h : Large X) : 0 < X := by linarith [h.base]
lemma lp (h : Large X) : 0 < log X := by linarith [h.height]
lemma lo (h : Large X) : 1 ≤ log X := by linarith [h.height]
lemma cp (h : Large X) : 0 < cut X := pow_pos h.lp _
lemma XH (h : Large X) : X ≤ (extent X:ℝ) := (ext_bounds (by linarith [h.base] : 1 ≤ X)).1
lemma HX (h : Large X) : (extent X:ℝ) ≤ 2*X := (ext_bounds (by linarith [h.base] : 1 ≤ X)).2
lemma Hpos (h : Large X) : 1 ≤ extent X :=
  Nat.cast_le (α:=ℝ) |>.mp (by rw [Nat.cast_one];linarith [h.XH,h.base])
lemma pow_le (h : Large X) {n : ℕ} (hn : n ≤ 24) : log X ^ n ≤ floorW X :=
  (pow_le_pow_right₀ h.lo hn).trans h.window
lemma cW (h : Large X) : cut X ≤ floorW X := h.pow_le (by decide)
lemma lZ (h : Large X) : log X ≤ ceilingZ X := by
  simpa only [pow_one] using (h.pow_le (by decide : 1 ≤ 24)).trans h.wide
lemma ztwo (h : Large X) : 2 ≤ ceilingZ X := by linarith [h.height,h.lZ]
lemma zx (h : Large X) : ceilingZ X ≤ X := by
  exact (le_self_pow₀ (by linarith [h.ztwo] : 1 ≤ ceilingZ X)
    (by decide : 4 ≠ 0)).trans h.gap.le
lemma minor_inputs (h : Large X) :
    pool X ⊆ Icc 1 (extent X) ∧
    ∀ p ∈ pool X, cut X ≤ p ∧ 2*p*(cut X*p/X) < 1 := by
  constructor
  · intro p hp
    obtain ⟨hp,_,hb⟩ := pool_mem hp
    exact mem_Icc.mpr ⟨hp.pos,Nat.cast_le.mp (hb.trans (h.zx.trans h.XH))⟩
  intro p hp
  obtain ⟨_,ha,hb⟩ := pool_mem hp
  refine ⟨h.cW.trans ha.le,?_⟩
  rw [← mul_div_assoc,div_lt_one h.pos]
  have hc := h.cW.trans h.wide
  have hcp := h.cp
  refine lt_of_le_of_lt ?_ h.gap
  rw [show ceilingZ X ^ 4 = ceilingZ X * ceilingZ X * (ceilingZ X * ceilingZ X) by ring]
  have ht := h.ztwo
  gcongr
lemma harm (h : Large X) : MaassReduction.harmonic (extent X) 1 ≤ 3 * log X := by
  have hb := harmonic_upper h.Hpos (C:=1) le_rfl
  norm_num at hb
  linarith only [hb,(ext_logs h.base).2.1,h.height]
end Large
lemma squeeze (hx : Large X) :
    (3*log X) * (20*X^2/cut X * (3*log X)) ≤ (X/log X)^2 := by
  have hl := hx.lp
  unfold cut
  have hc : 180 ≤ log X ^ (4:ℕ) :=
    (by linarith [hx.height] : 180 ≤ log X).trans (le_self_pow₀ hx.lo (by decide))
  field_simp
  nlinarith only [hc,mul_le_mul_of_nonneg_left hc (sq_nonneg X)]
theorem minor (hx : Large X) (hα : ¬ Major X (cut X) α) (hg : Bounded g) :
    ‖wave (Icc 1 (extent X)) (mark (pool X) g) α‖ ≤ X/log X := by
  have hX := hx.pos
  have hl := hx.lp
  have ht := hx.cp
  have hm := mark_bound hg (Q:=pool X) (fun p hp => (pool_mem hp).1) (extent X) α
  have he := gram_est hX ht hα hx.minor_inputs.1 hx.minor_inputs.2 hx.HX
  apply le_of_sq_le_sq _ (by positivity)
  refine hm.trans ((mul_le_mul hx.harm (he.trans (mul_le_mul_of_nonneg_left hx.harm
    (by positivity))) ?_ (by positivity)).trans (squeeze hx))
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
end GLPrime.Circle
end
end

-- Rms.Sift
section
noncomputable section
open Finset Filter OGP.Model MaassReduction HolShift HolShift.Sieve
open scoped Real Classical
open Real (exp log)
namespace GLPrime.Circle
variable {S : Finset ℕ} {h : ℤ} {X : ℝ} {H p n q : ℕ}
def missed (h : ℤ) (X : ℝ) (n : ℕ) :=
  let B := prodAt (localB (sievePrimes 1 X h))
  B n * B (hop h n)
lemma missed_nn (h : ℤ) (X : ℝ) (n : ℕ) : 0 ≤ missed h X n :=
  mul_nonneg ((under_b _).prod_nn _) ((under_b _).prod_nn _)
lemma sift_load (hs : S ⊆ primes H) :
    loadSum (localB S) (localB S) (primes H) = -2*unionMass plain S := by
  rw [loadSum,unionMass,mul_sum,← inter_eq_right.mpr hs,← sum_ite_mem]
  refine sum_congr rfl fun p hp => ?_
  by_cases hv : p ∈ S
  · norm_num [loadAt,localB,hv,hp,plain,div_eq_mul_inv]
  norm_num [loadAt,localB,hv]
lemma sift_load_eventually :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
    loadSum (localB (sievePrimes 1 X h)) (localB (sievePrimes 1 X h)) (primes (extent X)) ≤
    (-7/4) * OGP.Gain.Pairs.center (extent X) := by
  filter_upwards [coverage (by norm_num : (0:ℝ)<1/16),
    ext_top.eventually (plain_lower (by norm_num : (0:ℝ)<1/16))]
    with X hs hp h hh hx
  obtain ⟨hv,hw⟩ := hs h hh hx
  rw [sift_load hv]
  have he : unionMass plain (primes (extent X) \ sievePrimes 1 X h) =
      unionMass plain (primes (extent X)) - unionMass plain (sievePrimes 1 X h) :=
    sum_sdiff_eq_sub hv
  linarith only [hp,hw,he]
lemma sifted :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
    (∑ n ∈ link h (extent X), missed h X n) ≤ rate (extent X) (-3/2) := by
  filter_upwards [sift_load_eventually,
    ext_top.eventually (sieve_log (poly_envelope 0) 0 (by norm_num : (0:ℝ)<1/4) 0)]
    with X hc hs h hh hx
  let S := sievePrimes 1 X h
  have he : ∀ p ∈ S, ¬p ∣ 1 := fun p hp => (pool_mem (mem_filter.mp hp).1).1.not_dvd_one
  have hf : ∀ p ∈ S, ¬p ∣ h.natAbs := fun p hp ht =>
    (mem_filter.mp hp).2.2 ((cast_dvd_shift p h).mpr ht)
  have hu := hs h 0 1 (by decide) (by simp) _ _ (under_b S) (under_b S)
    (flat_b he) (flat_b he) (flat_b hf) _ (hc h hh hx)
  have ht : Sieve.slice h 0 1 (extent X) = link h (extent X) := by
    ext; simp [Sieve.slice,Int.modEq_iff_dvd]
  rw [apSum,ht,Nat.cast_one,div_one,show (-7:ℝ)/4+1/4= -3/2 by norm_num] at hu
  exact hu
def lightCost (X : ℝ) := X*log X ^ (-3/2:ℝ)
lemma sift_cost (hx : Large X) : rate (extent X) (-3/2) ≤ 2 * lightCost X := by
  rw [rate,lightCost,← mul_assoc]
  have hl := hx.lp
  have hb := Real.rpow_le_rpow_of_nonpos hl (ext_logs hx.base).1 (by norm_num : (-3:ℝ)/2 ≤ 0)
  exact mul_le_mul hx.HX hb (Real.rpow_nonneg (hl.trans_le (ext_logs hx.base).1).le _)
    (by linarith [hx.pos])
lemma cost_high (hx : Large X) : X/log X ^ (2:ℕ) ≤ lightCost X := by
  rw [lightCost,div_eq_mul_inv,← Real.rpow_natCast,← Real.rpow_neg hx.lp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx.lo (by norm_num)) hx.pos.le
lemma small_pool (hx : Large X) : ((pool X).card:ℝ) ≤ lightCost X := by
  have hz : 2 ≤ ceilingZ X := hx.ztwo
  have hp : (0:ℝ) < ceilingZ X := by linarith
  have hh : ((pool X).card:ℝ) ≤ ceilingZ X := by
    refine (Nat.cast_le.mpr (card_le_card (show pool X ⊆ Icc 1 ⌊ceilingZ X⌋₊ from
      filter_subset _ _))).trans ?_
    simpa using Nat.floor_le hp.le
  have hl := hx.lp
  refine le_trans ?_ (cost_high hx)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (b:=ceilingZ X * ceilingZ X ^ 2) (by have := hx.lZ; gcongr) ?_
  rw [← pow_succ']
  exact (pow_le_pow_right₀ (by linarith : 1 ≤ ceilingZ X) (by decide : 3 ≤ 4)).trans hx.gap.le
lemma small_repeated (hx : Large X) :
    ((repeated (pool X) (extent X)).card:ℝ) ≤ 4 * lightCost X := by
  let w := ⌊floorW X⌋₊
  have hw : log X ^ (2:ℕ) ≤ floorW X := hx.pow_le (by decide)
  have h₂ : 2 ≤ log X ^ (2:ℕ) := by nlinarith [hx.height]
  have hw' : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 2)
    (Nat.le_floor (by push_cast;exact h₂.trans hw))
  have hv (p : ℕ) (hp : p ∈ pool X) : w < p := Nat.floor_lt
    (Real.exp_pos _).le |>.mpr (pool_mem hp).2.1
  refine (repeated_card _ _ hw' hv).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (cost_high hx) (by norm_num : (0:ℝ)≤4)))
  have hl := hx.lp
  have hg : log X ^ 2 ≤ 2*(w:ℝ) := by
    unfold w
    linarith only [h₂,hw,Nat.lt_floor_add_one (floorW X)]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hX := hx.pos
  exact (mul_le_mul hx.HX hg (sq_nonneg _) (by positivity)).trans_eq (by ring)
end GLPrime.Circle
end
end

-- Rms.Rest
section
noncomputable section
open Finset Filter OGP.Model MaassReduction HolShift HolShift.Sieve
open scoped Real Classical
open Real (log)
namespace GLPrime.Circle
variable {N p h m : ℕ} {g : ℕ → ℂ} {X : ℝ}
def coeff (θ : ℕ → ℝ) (m p : ℕ) := (log p:ℂ) * U m (θ p)
lemma coeff_le (θ : ℕ → ℝ) (m : ℕ) (hp : p.Prime) :
    ‖coeff θ m p‖ ≤ ((m:ℝ)+1)*log p := by
  have hl : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,mul_comm]
  exact mul_le_mul_of_nonneg_right (U_norm _ _) hl
lemma coeff_X (θ : ℕ → ℝ) (m : ℕ) (hx : Large X) (hp : p ∈ good N X) :
    ‖coeff θ m p‖ ≤ ((m:ℝ)+1)*log X := by
  obtain ⟨hr,_,ha⟩ := (mem_good hx.pos.le).mp hp
  exact (coeff_le θ m hr).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (Nat.cast_pos.mpr hr.pos) ha) (by positivity))
lemma hop_pos (p h : ℕ) : hop (h:ℤ) p = p+h := by unfold hop; omega
lemma linked (hx : Large X) (hh : h ∈ Icc 1 ⌊X⌋₊) :
    good N X ⊆ link h (extent X) := by
  intro p hp
  obtain ⟨hp,_,hw⟩ := (mem_good hx.pos.le).mp hp
  have hv := (Nat.le_floor_iff hx.pos.le).mp (mem_Icc.mp hh).2
  rw [link_mem,hop_pos]
  refine ⟨⟨hp.pos,Nat.cast_le.mp (hw.trans hx.XH)⟩,by have := hp.pos; omega,?_⟩
  apply Nat.le_floor
  push_cast
  linarith
lemma miss_one (hx : Large X) (hh : h ∈ Icc 1 ⌊X⌋₊) (hp : p ∈ good N X)
    (ht : p ∉ pool X) (hu : p+h ∉ repeated (pool X) (extent X))
    (hc : ¬ clean (pool X) (p+h)) : missed h X p = 1 := by
  obtain ⟨hb,hl⟩ := (link_mem.mp (linked hx hh hp)).2
  rw [hop_pos] at hb hl
  have hr := (mem_filter.mp hp).2.1
  have ht₁ : tags (pool X) p = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro r hm
    obtain ⟨hs,hd⟩ := mem_filter.mp hm
    exact ht ((Nat.prime_dvd_prime_iff_eq (pool_mem hs).1 hr).mp hd ▸ hs)
  have ht₂ : tags (pool X) (p+h) = 0 := by
    by_contra! hn
    refine hc ⟨Nat.one_le_iff_ne_zero.mpr hn,fun r hs hd => hu ?_⟩
    exact mem_biUnion.mpr ⟨r,hs,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),
      Nat.ne_of_gt hb,hd⟩⟩
  have hs : sievePrimes 1 X h ⊆ pool X := filter_subset _ _
  simp only [missed,hop_pos,(unmarked_outside hs ht₁ 0).2,(unmarked_outside hs ht₂ 0).2,
    one_mul]
lemma replace_error (hx : Large X) (hh : h ∈ Icc 1 ⌊X⌋₊) (hp : p ∈ good N X)
    (hg : Bounded g) :
    ‖g (p+h) - mark (pool X) g (p+h)‖ ≤ 2 * ((if p ∈ pool X then 1 else 0) +
      (if p+h ∈ repeated (pool X) (extent X) then 1 else 0) + missed h X p) := by
  have hb : 0 < p+h := Nat.add_pos_left (mem_filter.mp hp).2.1.pos _
  obtain ⟨hc,ht⟩ := replace hg (Q:=pool X) (fun r hr => (pool_mem hr).1)
  have hn := missed_nn h X p
  by_cases hu : clean (pool X) (p+h)
  · rw [hc _ hb hu,sub_self,norm_zero]
    positivity
  refine (norm_sub_le _ _).trans ((add_le_add (hg.1 _ hb) (ht _ hb)).trans ?_)
  split_ifs with hs hv hv
  · linarith
  · linarith
  · linarith
  rw [miss_one hx hh hp hs hv hu]
  norm_num
lemma rest_eventually : ∀ᶠ X : ℝ in atTop, ∀ (N h : ℕ) (g : ℕ → ℂ),
    h ∈ Icc 1 ⌊X⌋₊ → Bounded g →
    (∑ p ∈ good N X, ‖g (p+h)-mark (pool X) g (p+h)‖) ≤ 14 * lightCost X := by
  filter_upwards [large,sifted] with X hx hs N h g hh hg
  have hh₁ : 0 < (h:ℤ) := by exact_mod_cast (mem_Icc.mp hh).1
  have hh₂ := hs h (abs_pos.mpr hh₁.ne') (by
    rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (Nat.le_floor_iff hx.pos.le).mp (mem_Icc.mp hh).2)
  refine (sum_le_sum fun p hp => replace_error hx hh hp hg).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
  have h₁ := (Nat.cast_le.mpr (card_le_card (show (good N X).filter (· ∈ pool X) ⊆
    pool X from fun _ hp => (mem_filter.mp hp).2))).trans (small_pool hx)
  have h₂ : ((good N X).filter (fun p => p+h ∈ repeated (pool X) (extent X))).card ≤
      (repeated (pool X) (extent X)).card := by
    apply card_le_card_of_injOn (·+h)
    · exact fun p hp => (mem_filter.mp hp).2
    exact fun p _ r _ he => Nat.add_right_cancel he
  have h₃ := (sum_le_sum_of_subset_of_nonneg (linked (N:=N) hx hh)
    (fun n _ _ => missed_nn _ _ n)).trans (hh₂.trans (sift_cost hx))
  linarith only [h₁,(Nat.cast_le.mpr h₂).trans (small_repeated hx),h₃]
lemma rest_sq (hx : Large X) (h : ℕ) (θ : ℕ → ℝ) (m : ℕ)
    (he : (∑ p ∈ good N X, ‖g (p+h)-mark (pool X) g (p+h)‖) ≤ 14 * lightCost X) :
    ‖correlation (good N X) (coeff θ m) g h -
      correlation (good N X) (coeff θ m) (mark (pool X) g) h‖^2 ≤
        196*((m:ℝ)+1)^2*X^2/log X := by
  rw [correlation,correlation,← sum_sub_distrib]
  have hl := hx.lp
  have hv := hx.pos
  have hu : ‖∑ p ∈ good N X,
      (coeff θ m p * g (p+h) - coeff θ m p * mark (pool X) g (p+h))‖ ≤
      ((m:ℝ)+1)*log X * (14*lightCost X) := by
    refine (norm_sum_le _ _).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity)))
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right (coeff_X θ m hx hp) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq ?_
  rw [lightCost,mul_pow,mul_pow (14:ℝ),mul_pow X,← Real.rpow_mul_natCast hl.le]
  norm_num
  field_simp
end GLPrime.Circle
end
end

-- Rms.Major
section
noncomputable section
open Finset Filter OGP.Grid OGP.Model OGP.Gain.Pairs HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Circle
variable {N p H M m q : ℕ} {S : Finset ℕ} {f : ℕ → ℂ} {X T E β α : ℝ}
lemma step (n : ℕ) (x : ℝ) : ‖tone (n+1) x-tone n x‖ ≤ 2*π*|x| := by
  have he : tone 1 x = Complex.exp (Complex.I * ((↑(2*π*x):ℂ))) := by
    unfold tone
    push_cast
    ring_nf
  rw [tone_plus,← mul_sub_one,norm_mul,tone_norm,one_mul,he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
lemma by_parts (β : ℝ) (he : 0 ≤ E)
    (hf : ∀ n ≤ H, ‖∑ p ∈ range (n+1), f p‖ ≤ E) :
    ‖∑ p ∈ range (H+1), f p * tone p β‖ ≤ E * (1 + H*(2*π*|β|)) := by
  have h := sum_range_by_parts' f (fun p => tone p β) (H+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at h
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,tone_norm,mul_one]
  have hr : ‖∑ i ∈ range H, (∑ j ∈ range (i+1), f j) *
      (tone (i+1) β-tone i β)‖ ≤ H*(E*(2*π*|β|)) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (E*(2*π*|β|)) ?_).trans_eq
      (by rw [card_range,nsmul_eq_mul]))
    intro i hi
    rw [norm_mul]
    exact mul_le_mul (hf _ (mem_range.mp hi).le) (step i β) (norm_nonneg _) he
  exact (add_le_add (hf _ le_rfl) hr).trans_eq (by ring)
lemma tone_residue (hq : 0 < q) (a : ℤ) (p : ℕ) :
    tone p (a/q) = tone (p % q) (a/q) := by
  let d : ℕ := p/q
  have he : (p:ℝ)*(a/q) = ((p % q:ℕ):ℝ)*(a/q)+↑((d:ℤ)*a) := by
    have ht := congrArg (fun t : ℕ => (t:ℝ)) (Nat.mod_add_div p q)
    change ((p % q + q*d : ℕ):ℝ) = (p:ℝ) at ht
    push_cast at ht ⊢
    field_simp
    rw [ht]; ring
  have ht (t : ℕ) : tone 1 (t*(a/q)) = tone t (a/q) := by rw [tone_mul,mul_one]
  rw [← ht,he,tone_shift,ht]
lemma rational_sum (hq : 0 < q) (a : ℤ)
    (hf : ∀ b < q, ‖∑ p ∈ S.filter (fun p => p % q=b), f p‖ ≤ E) :
    ‖wave S f (a/q)‖ ≤ q*E := by
  have hu : ∀ i ∈ S, i % q ∈ range q := fun i _ => mem_range.mpr (Nat.mod_lt i hq)
  rw [wave,← sum_fiberwise_of_maps_to hu]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ E ?_).trans_eq
    (by rw [card_range,nsmul_eq_mul]))
  intro b hb
  have he : (∑ p ∈ S.filter (fun p => p % q=b), f p * tone p (a/q)) =
      (∑ p ∈ S.filter (fun p => p % q=b), f p)*tone b (a/q) := by
    rw [sum_mul]
    exact sum_congr rfl fun p hp => by rw [tone_residue hq a p,(mem_filter.mp hp).2]
  rw [he,norm_mul,tone_norm,mul_one]
  exact hf b (mem_range.mp hb)
def restrictPrime (N : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  if n.Prime ∧ ¬ n ∣ N then f n else 0
lemma restrictSum (N H : ℕ) (f : ℕ → ℂ) :
    (∑ p ∈ range (H+1), restrictPrime N f p) = ∑ p ∈ good N H, f p := by
  have hv : (range (H+1)).filter (fun p => p.Prime ∧ ¬p ∣ N) = good N H := by
    ext p
    rw [mem_filter,mem_range,Nat.lt_succ_iff,mem_good (Nat.cast_nonneg H),Nat.cast_le]
    tauto
  rw [← hv,sum_filter]
  rfl
lemma partial_wave (N H : ℕ) (α β : ℝ) (he : 0 ≤ E)
    (hf : ∀ h ≤ H, ‖wave (good N h) f α‖ ≤ E) :
    ‖wave (good N H) f (α+β)‖ ≤ E * (1 + H*(2*π*|β|)) := by
  let g := restrictPrime N fun p => f p * tone p α
  have ht : ∀ h ≤ H, ‖∑ p ∈ range (h+1), g p‖ ≤ E := by
    intro h hh
    unfold g
    rw [restrictSum]
    exact hf h hh
  rw [wave,← restrictSum]
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (by_parts β he ht)
  intro p _
  simp only [g,restrictPrime,tone_add,ite_mul,zero_mul,mul_assoc]
def OnProgressions (N : ℕ) (f : ℕ → ℂ) (X T E : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ T → ∀ b < q, ∀ H ≤ ⌊X⌋₊,
    ‖∑ p ∈ (good N H).filter (fun p => p % q=b), f p‖ ≤ E
lemma good_floor (N : ℕ) (X : ℝ) : good N (⌊X⌋₊:ℝ) = good N X := by simp [good]
lemma major_wave (hx : 0 < X) (he : 0 ≤ E) (hα : Major X T α)
    (hf : OnProgressions N f X T E) :
    ‖wave (good N X) f α‖ ≤ T * E * (1 + 2*π*T^2) := by
  obtain ⟨q,a,hq,hT,hβ⟩ := hα
  have ht := Nat.cast_nonneg (α:=ℝ) q |>.trans hT
  let β := α-(a:ℝ)/q
  have hw : ∀ h ≤ ⌊X⌋₊, ‖wave (good N h) f (a/q)‖ ≤ T*E :=
    fun h hh => (rational_sum hq a (fun b hb => hf q hq hT b hb h hh)).trans
      (mul_le_mul_of_nonneg_right hT he)
  rw [← good_floor,show α = a/q + β by unfold β; ring]
  refine (partial_wave N ⌊X⌋₊ (a/q) β (mul_nonneg ht he) hw).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (mul_nonneg ht he))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul (Nat.floor_le hx.le) hβ (abs_nonneg _) hx.le).trans_eq
    (by field_simp)) (by positivity)
lemma neg_major (hα : Major X T α) : Major X T (-α) := by
  obtain ⟨q,a,hq,ht,h⟩ := hα
  exact ⟨q,-a,hq,ht,by rw [Int.cast_neg,neg_div,neg_sub_neg,abs_sub_comm]; exact h⟩
lemma major (hx : Large X) (hα : Major X (cut X) α)
    (hf : OnProgressions N f X (cut X) (X/log X ^ (26:ℕ))) :
    ‖wave (good N X) f (-α)‖ ≤ X/log X := by
  have hl := hx.lp
  have hX := hx.pos
  refine (major_wave hx.pos (by positivity) (neg_major hα) hf).trans ?_
  have hv : 1 + 2*π*cut X^2 ≤ log X * cut X^2 := by
    have hc : 1 ≤ cut X ^ 2 := one_le_pow₀ (one_le_pow₀ hx.lo)
    nlinarith only [hc,mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_lt_four,hx.height] : 1 + 2*π ≤ log X) (by linarith : 0 ≤ cut X^2)]
  refine (mul_le_mul_of_nonneg_left hv (by unfold cut; positivity :
    0 ≤ cut X*(X/log X ^ (26:ℕ)))).trans_eq ?_
  unfold cut
  field_simp
end GLPrime.Circle
end
end

-- Rms.Bound
section
noncomputable section
open Finset Filter OGP OGP.Gain.Pairs OGP.Model MaassReduction HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Circle
variable {N p h m : ℕ} {g : ℕ → ℂ} {θ : ℕ → ℝ} {X : ℝ}
lemma total_bound : ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, (∑ p ∈ good N X, logwt p) ≤ 2*X := by
  filter_upwards [eventually_ge_atTop (0:ℝ),tendsto_nat_floor_atTop.eventually
    (Prime.pnt (by norm_num : (0:ℝ) < 1))] with X hx hp N
  rw [← good_floor]
  exact (good_le N _).trans (by linarith only [(abs_le.mp hp).2,Nat.floor_le hx])
lemma l2_prime (hx : Large X) (hs : (∑ p ∈ good N X, logwt p) ≤ 2*X)
    (θ : ℕ → ℝ) (m : ℕ) :
    (∑ p ∈ good N X, ‖coeff θ m p‖^2) ≤ 2*((m:ℝ)+1)^2*X*log X := by
  have hl := hx.lp
  have he : 2*((m:ℝ)+1)^2*X*log X = ((m:ℝ)+1)^2 * log X * (2*X) := by ring
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [sq]
  refine (mul_le_mul (coeff_X θ m hx hp) (coeff_le θ m (mem_filter.mp hp).2.1)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold logwt
  ring
lemma l2_mark (hx : Large X) (hg : Bounded g) :
    (∑ n ∈ Icc 1 (extent X), ‖mark (pool X) g n‖^2) ≤ 2*X := by
  have hu := (replace hg (Q:=pool X) (fun r hr => (pool_mem hr).1)).2
  refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
  · intro n hn
    exact pow_le_one₀ (norm_nonneg _) (hu n (mem_Icc.mp hn).1)
  simpa using hx.HX
lemma good_range (hx : Large X) (N : ℕ) : good N X ⊆ range (extent X+1) := by
  intro n hn
  exact mem_range.mpr (Nat.lt_succ_of_le
    (Nat.cast_le.mp (((mem_good hx.pos.le).mp hn).2.2.trans hx.XH)))
lemma shift_range (hx : Large X) : Icc 1 ⌊X⌋₊ ⊆ range (extent X+1) := by
  intro n hn
  exact mem_range.mpr (Nat.lt_succ_of_le
    (Nat.cast_le.mp (((Nat.le_floor_iff hx.pos.le).mp (mem_Icc.mp hn).2).trans hx.XH)))
lemma shift_sum (hx : Large X) (hs : (∑ p ∈ good N X, logwt p) ≤ 2*X)
    (hu : ∀ x : ℝ, ‖wave (good N X) (coeff θ m) (-x)‖ ≤ X/log X ∨
      ‖wave (Icc 1 (extent X)) (mark (pool X) g) x‖ ≤ X/log X)
    (hg : Bounded g) :
    (∑ h ∈ Icc 1 ⌊X⌋₊, ‖correlation (good N X) (coeff θ m) (mark (pool X) g) h‖^2)
     ≤ 4*((m:ℝ)+1)^2*X^3/log X := by
  have ht : Icc 1 (extent X) ⊆ range (extent X+1) :=
    fun _ hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
  have hH : ∀ h ∈ Icc 1 ⌊X⌋₊, ∀ p ∈ good N X, p+h ∈ Icc 1 (extent X) := by
    intro h hh p hp
    rw [← hop_pos]
    exact link_right (linked hx hh hp)
  have hr := arcs (Nat.succ_pos _) (good_range hx N) ht (shift_range hx) hH
    (coeff θ m) (mark (pool X) g) hu
  refine hr.trans ((add_le_add (mul_le_mul_of_nonneg_left (l2_mark hx hg) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (l2_prime hx hs θ m) (sq_nonneg _))).trans ?_)
  have hl := hx.lp
  have hv := hx.pos
  have hm : 1 ≤ ((m:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have hb : 2*X ≤ 2*((m:ℝ)+1)^2*X*log X :=
    (show 2*X = 2*(1:ℝ)*X*1 by ring).le.trans
      (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (by norm_num)) hv.le) hx.lo zero_le_one (by positivity))
  exact (add_le_add (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) le_rfl).trans_eq
    (by field_simp; ring)
lemma sq_pair (z w : ℂ) : ‖z‖^2 ≤ 2*‖w‖^2 + 2*‖z-w‖^2 := by
  have ht := norm_add_le (z-w) w
  rw [sub_add_cancel] at ht
  nlinarith only [sq_nonneg (‖z-w‖-‖w‖),pow_le_pow_left₀ (norm_nonneg _) ht 2]
lemma combine (hx : Large X) (hs : (∑ p ∈ good N X, logwt p) ≤ 2*X)
    (hu : ∀ x : ℝ, ‖wave (good N X) (coeff θ m) (-x)‖ ≤ X/log X ∨
      ‖wave (Icc 1 (extent X)) (mark (pool X) g) x‖ ≤ X/log X)
    (hg : Bounded g)
    (he : ∀ h ∈ Icc 1 ⌊X⌋₊,
     (∑ p ∈ good N X, ‖g (p+h)-mark (pool X) g (p+h)‖) ≤ 14 * lightCost X) :
    energy N θ X g m ≤ 400*((m:ℝ)+1)^2*X^3/log X := by
  have hl := hx.lp
  have hv := hx.pos
  have hb := shift_sum hx hs hu hg
  unfold energy
  refine (sum_le_sum (fun h hh => (sq_pair (correlation (good N X) (coeff θ m) g h)
    (correlation (good N X) (coeff θ m) (mark (pool X) g) h)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (rest_sq hx h θ m (he h hh))
      (by norm_num))))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num))
    (mul_le_mul_of_nonneg_right (Nat.floor_le hv.le) (by positivity))).trans_eq ?_
  ring
end GLPrime.Circle
end
end

end Ogp01RmsProof
