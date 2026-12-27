import Mathlib
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS
import Conjectures.TriangleLogSaving.Zb01

/-!
A pulse for a specified ordinate.

Use two circular grids, one for each sign of the unwanted frequencies.
In each cell, pair every prescribed root with its reflection in the
cell center. Fill the remaining places by coincident pairs. The paired
factors differ from their centered models only to second order. Moving
the evaluation point radially controls their product and its reciprocal,
except in two central cells where we pay the stated separation factors.

Littlewood's counting estimate permits O(log T / log log T) places per
cell of width comparable to 1 / log log T. The loss from those two cells
is therefore polynomial. Fourier coefficient bounds produce a short
sum of shifted bumps. Taking its real and even parts and adding a broad
nonnegative plateau made from zero-annihilating atoms gives the window.
-/

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset
namespace ZeroPulse
def rot (t : ℝ) := Complex.exp ((t:ℂ)*Complex.I)
@[simp] lemma rot_zero : rot 0 = 1 := by simp [rot]
@[simp] lemma rot_norm (t : ℝ) : ‖rot t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma rot_add (s t : ℝ) : rot (s+t) = rot s * rot t := by
  simp [rot, add_mul, Complex.exp_add]
lemma rot_neg (s : ℝ) : rot (-s) = conj (rot s) := by simp [rot, ← Complex.exp_conj]
lemma chord (t : ℝ) : ‖1-rot t‖ = 2 * |Real.sin (t/2)| := by
  have aux : rot (t/2) - rot (-(t/2)) = (2:ℂ)*(Real.sin (t/2) : ℂ)*Complex.I := by
    rw [rot_neg, rot, Complex.exp_ofReal_mul_I]
    simp only [map_add,map_mul,Complex.conj_I,Complex.conj_ofReal]; ring
  rw [norm_sub_rev, show rot t-1 = rot (t/2) * (rot (t/2) - rot (-(t/2))) by
    rw [mul_sub, ← rot_add, ← rot_add, add_neg_cancel, rot_zero]; ring_nf]
  rw [aux, norm_mul, rot_norm, one_mul, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num
lemma near (n : ℕ) (hn : 0 < (n:ℝ)) (s : ℝ) (hs : |s| ≤ n) :
    2*|s|/n ≤ ‖1-rot (π*s/n)‖ := by
  rw [chord]
  have he (x : ℝ) : |Real.sin x| = |Real.sin (|x|)| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sin_neg, abs_neg]
  rw [he]
  rw [abs_div, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hm := Real.mul_le_sin (show 0 ≤ π*|s|/n/2 by positivity) (by field_simp; exact hs)
  convert mul_le_mul_of_nonneg_left (hm.trans (le_abs_self _)) (by norm_num : (0:ℝ) ≤ 2) using 1
  field_simp
lemma upper (n : ℕ) (hn : 0 < (n:ℝ)) (s : ℝ) :
    ‖1-rot (π*s/n)‖ ≤ (10/3)*|s|/n := by
  rw [chord]
  have hm : |Real.sin (π*s/n/2)| ≤ |π*s/n/2| := Real.abs_sin_le_abs
  rw [abs_div, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn, abs_of_pos (by norm_num : (0:ℝ)<2)] at hm
  apply (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans
  field_simp
  nlinarith [Real.pi_lt_d2,abs_nonneg s]
lemma radial (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (r : ℝ) :
    ‖(r:ℂ)*z-w‖^2 = r * ‖z-w‖^2 + (r-1)^2 := by
  rw [Complex.sq_norm,Complex.sq_norm, Complex.normSq_sub,Complex.normSq_sub,
      Complex.normSq_mul,Complex.normSq_ofReal, ← Complex.sq_norm, ← Complex.sq_norm, hz, hw,
      mul_assoc (r:ℂ) z, Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re]
  ring
lemma pair_id (z w : ℂ) (t : ℝ) :
    (z-w*rot t)*(z-w*rot (-t)) = (z-w)^2+z*w*(‖1-rot t‖^2:ℝ) := by
  have he : ((‖1-rot t‖^2:ℝ):ℂ) = (1-rot t)*(1-rot (-t)) := by
    rw [rot_neg,show 1 - conj (rot t) = conj (1-rot t) by simp, Complex.mul_conj, Complex.sq_norm]
  have hm : rot t * rot (-t) = 1 := by rw [← rot_add, add_neg_cancel,rot_zero]
  rw [he]; linear_combination (w^2-z*w) * hm

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset
namespace ZeroPulse

def c (n j : ℕ) : ℝ := (j:ℝ)+1/2-n
def atom (n : ℕ) (x : ℝ) := rot (π*x/n)
def rim (n : ℕ) : ℝ := 1+12/(n:ℝ)
def limit : ℝ := (Real.exp 24+1)^2
lemma grid_prod {n : ℕ} (hn : 12 ≤ (n:ℝ)) (z : ℂ) :
    (∏ j ∈ range (2*n), (z-atom n (c n j))) = z^(2*n)+1 := by
  have hp : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let a := rot (π / (2*n))
  have ha : (-a)^(2*n) = -1 := by
    rw [Even.neg_pow (even_two_mul n)]
    unfold a rot
    rw [← Complex.exp_nat_mul, show ((2*n:ℕ):ℂ)*(((π/(2*n):ℝ):ℂ)*Complex.I) =
      (π:ℂ)*Complex.I by push_cast; field_simp [hnC]]
    exact Complex.exp_pi_mul_I
  have hr := X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp (2*n) (by omega)) (by omega) ha
  have he := congrArg (Polynomial.eval z) hr
  rw [eval_sub,eval_pow,eval_X,eval_C,eval_prod,sub_neg_eq_add] at he
  rw [he]
  apply prod_congr rfl
  intro j _
  rw [eval_sub,eval_X,eval_C]
  congr 1
  rw [← neg_one_mul a, ← Complex.exp_neg_pi_mul_I, ← Complex.exp_nat_mul]
  unfold a atom rot c
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [hnC]
  ring

lemma rlim {n : ℕ} (hn : 12 ≤ (n:ℝ)) :
    1 ≤ rim n ∧ rim n ≤ 2 ∧ (rim n)^(2*n) ≤ Real.exp 24 := by
  have hp : 0 < (n:ℝ) := by linarith
  have h : 1 ≤ rim n := by unfold rim; linarith [show 0 ≤ 12/(n:ℝ) by positivity]
  refine ⟨h, by unfold rim; field_simp; linarith, ?_⟩
  have hr : rim n ≤ Real.exp (12/n) := by rw [rim,add_comm]; exact Real.add_one_le_exp _
  apply (pow_le_pow_left₀ (by linarith) hr (2*n)).trans
  rw [← Real.exp_nat_mul]
  push_cast
  field_simp
  norm_num

lemma grid_limit {n : ℕ} (hn : 12 ≤ (n:ℝ)) {z : ℂ} (hz : ‖z‖ = 1) :
    (∏ j ∈ range (2*n), ‖(rim n:ℂ)*z-atom n (c n j)‖^2) ≤ limit := by
  rw [prod_pow, ← norm_prod,grid_prod hn]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_pow,norm_mul,Complex.norm_real,Real.norm_eq_abs,hz,mul_one,
    abs_of_pos (by linarith [(rlim hn).1] : 0 < rim n),norm_one]
  exact add_le_add_left (rlim hn).2.2 _

lemma boost {n : ℕ} (hn : 12 ≤ (n:ℝ)) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z-w‖^2 + 144/(n:ℝ)^2 ≤ ‖(rim n:ℂ)*z-w‖^2 := by
  rw [radial _ _ hz hw, show (rim n - 1)^2 = 144/(n:ℝ)^2 by unfold rim; ring]
  gcongr
  exact le_mul_of_one_le_left (sq_nonneg _) (rlim hn).1

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset
namespace ZeroPulse

def pin (n j : ℕ) (s : ℝ) : ℂ[X] :=
  (X-C (atom n s))*(X-C (atom n (2*c n j-s)))
@[simp] lemma atom_norm (n : ℕ) (s : ℝ) : ‖atom n s‖ = 1 := rot_norm _
lemma pin_id (n j : ℕ) (s : ℝ) (z : ℂ) :
    (pin n j s).eval z = (z-atom n (c n j))^2+
      z * atom n (c n j) * (‖1-atom n (s-c n j)‖^2:ℝ) := by
  rw [pin,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C]
  have h := pair_id z (atom n (c n j)) (π*(s-c n j)/n)
  unfold atom at *
  rw [← rot_add,← rot_add, show π*c n j / n + π*(s-c n j)/n = π*s/n by ring,
    show π*c n j/n + -(π*(s-c n j)/n) = π*(2*c n j-s)/n by ring] at h
  exact h
lemma shift_bound {n j : ℕ} {s : ℝ} (hn : 12 ≤ (n:ℝ)) (hs : |s-c n j| ≤ 3/4) :
    ‖1-atom n (s-c n j)‖^2 ≤ (25/4)/(n:ℝ)^2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hx := upper n hp (s-c n j)
  apply (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ (10:ℝ)/3*|s-c n j|/n by positivity) |>.mpr hx).trans
  rw [div_pow]
  gcongr
  nlinarith [abs_nonneg (s-c n j)]
lemma pin_upper {n j : ℕ} {s : ℝ} (hn : 12 ≤ (n:ℝ)) (hs : |s-c n j| ≤ 3/4)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(pin n j s).eval z‖ ≤ ‖(rim n:ℂ)*z - atom n (c n j)‖^2 := by
  rw [pin_id]
  apply (norm_add_le _ _).trans
  rw [norm_pow,norm_mul,norm_mul,hz,atom_norm,one_mul,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)]
  apply le_trans _ (boost hn hz (atom_norm _ _))
  gcongr
  apply (shift_bound hn hs).trans
  gcongr; norm_num

lemma far_calc {u e v : ℝ} (he : 0 ≤ e) (hu : 9 * e ≤ u) (hv : v ≤ 25/4*e) :
    u*u ≤ (u-v)*(u+144*e) := by
  have hb : 0 ≤ u+144*e := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hv hb,mul_le_mul_of_nonneg_right hu he]
lemma far_lower {n j : ℕ} {s : ℝ} (hn : 12 ≤ (n:ℝ)) (hs : |s-c n j| ≤ 3/4)
    (hj : 3/2 ≤ |c n j|) (hjn : |c n j| ≤ (n:ℝ)) :
    (‖1-atom n (c n j)‖^2)^2 ≤
      ‖(pin n j s).eval 1‖ * ‖(rim n:ℂ)-atom n (c n j)‖^2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hu : 9 * (1/(n:ℝ)^2) ≤ ‖1-atom n (c n j)‖^2 := by
    have hx : 3/(n:ℝ) ≤ ‖1-atom n (c n j)‖ :=
      le_trans (by gcongr; linarith) (near n hp _ hjn)
    convert pow_le_pow_left₀ (by positivity) hx 2 using 1; ring
  have ha := boost hn (norm_one (α:=ℂ)) (atom_norm n (c n j))
  rw [mul_one] at ha
  have hb : ‖1-atom n (c n j)‖^2 - ‖1-atom n (s-c n j)‖^2 ≤ ‖(pin n j s).eval 1‖ := by
    rw [pin_id]
    have h := norm_sub_norm_le ((1-atom n (c n j))^2) (-(1 * atom n (c n j) * (‖1-atom n (s-c n j)‖^2:ℝ)))
    rw [norm_pow,norm_neg,norm_mul,norm_mul,norm_one,atom_norm,one_mul,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sub_neg_eq_add] at h
    exact h
  rw [sq]
  apply (far_calc (v:=‖1-atom n (s-c n j)‖^2) (by positivity) hu (by rw [← mul_div_assoc,mul_one]; exact shift_bound hn hs)).trans
  apply mul_le_mul hb _ (by positivity) (norm_nonneg _)
  rw [← mul_div_assoc,mul_one]; exact ha

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset
namespace ZeroPulse

lemma close_lower {n j : ℕ} {s : ℝ} (hn : 12 ≤ (n:ℝ)) (hc : |c n j| = 1/2)
    (hs : |s| ≤ 2) (ht : 1/4 ≤ |2*c n j-s|) :
    (‖1-atom n (c n j)‖^2)^2 * |s| ≤
      ‖(pin n j s).eval 1‖ * ‖(rim n:ℂ)-atom n (c n j)‖^2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hu : ‖1-atom n (c n j)‖ ≤ 2/n :=
    (upper n hp _).trans (by rw [hc]; gcongr; norm_num)
  have ha := boost hn (norm_one (α:=ℂ)) (atom_norm n (c n j))
  rw [mul_one] at ha
  have hv : 144/(n:ℝ)^2 ≤ ‖(rim n:ℂ)-atom n (c n j)‖^2 :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans ha
  have ht' : |2*c n j-s| ≤ n := by
    apply (abs_sub _ _).trans
    rw [abs_mul,hc,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have he : (1:ℝ)/2/n ≤ ‖1-atom n (2*c n j-s)‖ := by
    apply le_trans _ (near n hp _ ht'); gcongr; linarith
  rw [pin,eval_mul,eval_sub,eval_sub,eval_X,eval_C,eval_C,norm_mul]
  calc
    _ ≤ ((2/(n:ℝ))^2)^2*|s| := by gcongr
    _ ≤ (2*|s|/n)*((1:ℝ)/2/n)*(144/(n:ℝ)^2) := by field_simp; linarith [abs_nonneg s]
    _ ≤ _ := by gcongr; exact near n hp _ (by linarith)

def toll (n j : ℕ) (L : ℝ) := if j = n ∨ j+1=n then 2*L else 1
structure Slot (n j : ℕ) (L : ℝ) where
  s : ℝ
  w : ℝ
  close : |s-c n j| ≤ 3/4
  small : j = n ∨ j+1=n → |s| ≤ 2 ∧ 1/4 ≤ |2*c n j-s| ∧ w ≤ 2*L*|s|
  low : 0 ≤ w
  high : w ≤ 1

lemma slot_lower {n j : ℕ} {L : ℝ} (hn : 12 ≤ (n:ℝ)) (hL : 1 ≤ L)
    (hj : j < 2*n) (q : Slot n j L) :
    (‖1-atom n (c n j)‖^2)^2 * q.w ≤
      ‖(pin n j q.s).eval 1‖ * ‖(rim n:ℂ)-atom n (c n j)‖^2 * toll n j L := by
  unfold toll
  split
  next h =>
    have hc : |c n j| = 1/2 := by
      unfold c
      rcases h with h|h
      · subst j; rw [show (n:ℝ)+1/2-n = 1/2 by ring,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      · subst n; push_cast; rw [show (j:ℝ)+1/2-(j+1) = -(1/2) by ring,abs_neg,
          abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    obtain ⟨hs,ht,hw⟩ := q.small h
    apply (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans
    rw [mul_comm (2*L),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (close_lower hn hc hs ht) (by linarith)
  next h =>
    rw [mul_one]
    apply (mul_le_of_le_one_right (sq_nonneg _) q.high).trans
    apply far_lower hn q.close
    · unfold c
      rcases lt_or_ge j n with hl|hl
      · have hi : (j:ℝ)+2 ≤ n := by exact_mod_cast (by omega : j+2 ≤ n)
        exact le_trans (by linarith) (neg_le_abs _)
      · have hi : (n:ℝ)+1 ≤ j := by exact_mod_cast (by omega : n+1 ≤ j)
        exact le_trans (by linarith) (le_abs_self _)
    · have hi : (j:ℝ)+1 ≤ 2*n := by exact_mod_cast (by omega : j+1 ≤ 2*n)
      unfold c; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset
namespace ZeroPulse

def lhs (n j : ℕ) := (‖1-atom n (c n j)‖^2)^2
def rhs (n j : ℕ) (z : ℂ) := ‖(rim n:ℂ)*z - atom n (c n j)‖^2

structure Good (n j : ℕ) (L : ℝ) (d : ℕ) (P : ℂ[X]) (w : ℝ) : Prop where
  pos : 0 ≤ w
  deg : P.natDegree ≤ d*2
  high : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ (rhs n j z)^d
  low : (lhs n j)^d * w ≤ ‖P.eval 1‖ * (rhs n j 1 * toll n j L)^d
variable {n j d e : ℕ} {L w v : ℝ} {P Q : ℂ[X]}
lemma Good.empty (n j : ℕ) (L : ℝ) : Good n j L 0 1 1 := by
  constructor <;> simp
lemma Good.add (h : Good n j L d P w) (k : Good n j L e Q v) :
    Good n j L (d+e) (P*Q) (w*v) := by
  have hL : 0 ≤ lhs n j := by unfold lhs; positivity
  have hR (z : ℂ) : 0 ≤ rhs n j z := by unfold rhs; positivity
  refine ⟨mul_nonneg h.pos k.pos,natDegree_mul_le.trans (by nlinarith [h.deg,k.deg]),?_,?_⟩
  · intro z hz
    rw [eval_mul,norm_mul,pow_add]
    exact mul_le_mul (h.high z hz) (k.high z hz) (norm_nonneg _) (pow_nonneg (hR z) _)
  rw [eval_mul,norm_mul,pow_add,pow_add,mul_mul_mul_comm,mul_mul_mul_comm ‖P.eval 1‖]
  exact mul_le_mul h.low k.low (mul_nonneg (pow_nonneg hL _) k.pos)
    ((mul_nonneg (pow_nonneg hL _) h.pos).trans h.low)

lemma Good.pow (h : Good n j L d P w) (m : ℕ) :
    Good n j L (m*d) (P^m) (w^m) := by
  induction m with
  | zero => simpa using Good.empty n j L
  | succ m ih => rw [Nat.succ_mul,pow_succ,pow_succ]; exact ih.add h

lemma Good.join {α : Type} (s : Finset α) (D : α → ℕ) (F : α → ℂ[X]) (W : α → ℝ)
    (h : ∀ x ∈ s, Good n j L (D x) (F x) (W x)) :
    Good n j L (∑ x ∈ s, D x) (∏ x ∈ s, F x) (∏ x ∈ s, W x) := by
  induction s using Finset.induction_on with
  | empty => simp; exact Good.empty n j L
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha,prod_insert ha]
    exact (h _ (mem_insert_self ..)).add (ih fun x hx => h x (mem_insert_of_mem hx))

lemma Slot.good (q : Slot n j L) (hn : 12 ≤ (n:ℝ)) (hj : j < 2*n) (hL : 1 ≤ L) :
    Good n j L 1 (pin n j q.s) q.w := by
  refine ⟨q.low,?_,?_,?_⟩
  · unfold pin; exact natDegree_mul_le.trans (by simp)
  · intro z hz; rw [pow_one]; exact pin_upper hn q.close hz
  · rw [pow_one,pow_one,← mul_assoc]
    simpa only [lhs,rhs,mul_one] using slot_lower hn hL hj q

lemma pad_good (hn : 12 ≤ (n:ℝ)) (hj : j < 2*n) (hL : 1 ≤ L) :
    Good n j L 1 (pin n j (c n j)) 1 := by
  have h : j=n ∨ j+1=n → |c n j| = 1/2 := by
    rintro (rfl|rfl) <;> unfold c <;> push_cast
    · rw [show (j:ℝ)+1/2-j=1/2 by ring,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    · rw [show (j:ℝ)+1/2-(j+1) = -(1/2) by ring,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hq : ∀ _ : j = n ∨ j+1=n, |c n j| ≤ 2 ∧ 1/4 ≤ |2*c n j-c n j| ∧ 1 ≤ 2*L*|c n j| := by
    intro hj'
    rw [show 2*c n j-c n j = c n j by ring,h hj']
    exact ⟨by norm_num,by norm_num,by linarith⟩
  exact (Slot.mk (n:=n) (j:=j) (L:=L) (c n j) 1 (by norm_num) hq zero_le_one le_rfl).good hn hj hL

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset
namespace ZeroPulse
variable {n j D : ℕ} {L : ℝ}
lemma toll_prod (hn : 12 ≤ (n:ℝ)) (L : ℝ) :
    (∏ j ∈ range (2*n), toll n j L) = (2*L)^2 := by
  have hp : 0 < n := by exact_mod_cast (by linarith : (0:ℝ)<n)
  have h (j : ℕ) : toll n j L = (if j=n then 2*L else 1) * (if j=n-1 then 2*L else 1) := by
    unfold toll; split_ifs <;> first | omega | ring
  simp_rw [h]
  rw [prod_mul_distrib, prod_ite_eq',prod_ite_eq',ite_eq_left (mem_range.mpr (by omega)),
    ite_eq_left (mem_range.mpr (by omega)), sq]
lemma lhs_prod (hn : 12 ≤ (n:ℝ)) : 1 ≤ ∏ j ∈ range (2*n), lhs n j := by
  unfold lhs
  rw [prod_pow,prod_pow,← norm_prod,grid_prod hn]
  norm_num

lemma rhs_nonneg (n j : ℕ) (z : ℂ) : 0 ≤ rhs n j z := by unfold rhs; positivity

lemma combine (hn : 12 ≤ (n:ℝ)) (_hL : 1 ≤ L) (p : ℕ → ℂ[X]) (w : ℕ → ℝ)
    (h : ∀ j ∈ range (2*n), Good n j L D (p j) (w j)) :
    let P := ∏ j ∈ range (2*n), p j
    P.natDegree ≤ 2*n*(D*2) ∧
    (∀ z, ‖z‖ = 1 → ‖P.eval z‖ ≤ limit^D) ∧
    (∏ j ∈ range (2*n), w j) ≤ ‖P.eval 1‖ * (limit*(2*L)^2)^D := by
  have hm (z : ℂ) (hz : ‖z‖=1) :
      (∏ j ∈ range (2*n), rhs n j z) ≤ limit := grid_limit hn hz
  refine ⟨(natDegree_prod_le _ _).trans ?_,?_,?_⟩
  · simpa using sum_le_sum (s:=range (2*n)) (fun j hj => (h j hj).deg)
  · intro z hz
    rw [eval_prod,norm_prod]
    apply (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j hj => (h j hj).high z hz)).trans
    rw [prod_pow]
    exact pow_le_pow_left₀ (prod_nonneg (fun _ _ => rhs_nonneg ..)) (hm z hz) _
  have ha := prod_le_prod₀ (fun j hj => mul_nonneg
    (pow_nonneg (show 0 ≤ lhs n j by unfold lhs; positivity) D) (h j hj).pos)
    (fun j hj => (h j hj).low)
  rw [prod_mul_distrib, prod_pow, prod_mul_distrib, prod_pow,
    prod_mul_distrib, toll_prod hn, ← norm_prod] at ha
  rw [eval_prod]
  apply le_trans (le_mul_of_one_le_left (prod_nonneg (fun j hj => (h j hj).pos))
    (one_le_pow₀ (lhs_prod hn) (n:=D)))
  apply ha.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (prod_nonneg (fun _ _ => rhs_nonneg ..)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (hm 1 (norm_one)) (sq_nonneg _)) D) (norm_nonneg _)

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset
namespace ZeroPulse
variable {n D : ℕ} {L : ℝ}
theorem pack {α : Type} (hn : 12 ≤ (n:ℝ)) (hL : 1 ≤ L)
    (S : Finset α) (k m : α → ℕ) (s w : α → ℝ)
    (hk : ∀ i ∈ S, k i ∈ range (2*n))
    (hs : ∀ i ∈ S, ∃ q : Slot n (k i) L, q.s = s i ∧ q.w = w i)
    (hc : ∀ j ∈ range (2*n), ∑ i ∈ S with k i = j, m i ≤ D) :
    ∃ P : ℂ[X], P.natDegree ≤ 2*n*(D*2) ∧ (∀ z, ‖z‖ = 1 → ‖P.eval z‖ ≤ limit^D) ∧
      (∏ i ∈ S, w i^m i) ≤ ‖P.eval 1‖ * (limit*(2*L)^2)^D ∧
      ∀ i ∈ S, (X-C (atom n (s i)))^m i ∣ P := by
  let B := fun j => S.filter fun i => k i = j
  let d := fun j => ∑ i ∈ B j, m i
  let p := fun j => (∏ i ∈ B j, pin n j (s i)^m i) * pin n j (c n j)^(D-d j)
  let W := fun j => ∏ i ∈ B j, w i^m i
  have hg (j : ℕ) (hj : j ∈ range (2*n)) : Good n j L D (p j) (W j) := by
    have he (i) (hi : i ∈ B j) : Good n j L (m i) (pin n j (s i)^m i) (w i^m i) := by
      obtain ⟨him,rfl⟩ := mem_filter.mp hi
      obtain ⟨q,hq,hq'⟩ := hs _ him
      rw [← hq,← hq']
      simpa only [mul_one] using (q.good hn (mem_range.mp hj) hL).pow (m i)
    have hh := Good.join (B j) m (fun i => pin n j (s i)^m i) (fun i => w i^m i) he
    have hr := hh.add ((pad_good hn (mem_range.mp hj) hL).pow (D-d j))
    change Good _ _ _ (d j+_) _ (W j*_) at hr
    rw [mul_one,Nat.add_sub_of_le (show d j ≤ D from hc j hj),one_pow,mul_one] at hr
    exact hr
  obtain ⟨h₁,h₂,h₃⟩ := combine hn hL p W hg
  refine ⟨_,h₁,h₂,?_,?_⟩
  · rw [← prod_fiberwise_of_maps_to hk (fun i => w i^m i)]; exact h₃
  intro i hi
  have hh : pin n (k i) (s i)^m i ∣ ∏ l ∈ B (k i), pin n (k i) (s l)^m l :=
    dvd_prod_of_mem _ (mem_filter.mpr ⟨hi,rfl⟩)
  apply dvd_trans _ (dvd_prod_of_mem p (hk i hi))
  exact dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_right _ _) _)
    (hh.trans (dvd_mul_right _ _))

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset
namespace ZeroPulse

def Place (n j : ℕ) (t : ℝ) : Prop := j ∈ range (2*n) ∧ |t-c n j| ≤ 3/4 ∧
  (j=n ∨ j+1=n → |t| ≤ 2 ∧ 1/4 ≤ |2*c n j-t|)

lemma place_pos {n : ℕ} (hn : 12 ≤ (n:ℝ)) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ (n:ℝ)/2) :
    ∃ j, Place n j t := by
  let j := ⌊t+1/4⌋₊
  have h₁ : (j:ℝ) ≤ t+1/4 := Nat.floor_le (by positivity)
  have h₂ : t+1/4 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : j < n := by exact_mod_cast (by linarith : (j:ℝ)<n)
  have hc : c n (n+j) = (j:ℝ)+1/2 := by unfold c; push_cast; ring
  refine ⟨n+j,mem_range.mpr (by omega),?_,?_⟩
  · rw [hc,abs_le]; constructor <;> linarith
  intro h
  have hj : j = 0 := by omega
  rw [hc]
  rw [hj] at h₂ ⊢
  push_cast at *
  rw [abs_of_nonneg ht]
  exact ⟨by linarith,le_trans (by linarith) (le_abs_self _)⟩

lemma place {n : ℕ} (hn : 12 ≤ (n:ℝ)) {t : ℝ} (ht : |t| ≤ (n:ℝ)/2) :
    ∃ j, Place n j t := by
  rcases le_total 0 t with h|h
  · exact place_pos hn h ((le_abs_self t).trans ht)
  obtain ⟨j,hj,hc,hk⟩ := place_pos hn (neg_nonneg.mpr h) ((neg_le_abs t).trans ht)
  have hh := mem_range.mp hj
  let l := 2*n-1-j
  have hl : l+j+1=2*n := by unfold l; omega
  have hl' : (l:ℝ)+j+1=2*n := by exact_mod_cast hl
  have he : c n l = -c n j := by unfold c; linarith
  refine ⟨l,mem_range.mpr (by omega),?_,?_⟩
  · rw [he,show t- -c n j = -(-t-c n j) by ring,abs_neg]; exact hc
  intro hh'
  obtain ⟨h₁,h₂⟩ := hk (by omega)
  rw [abs_neg] at h₁
  rw [he,show 2* -c n j - t = -(2*c n j - -t) by ring,abs_neg]
  exact ⟨h₁,h₂⟩

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset
open ZeroWindow AM110Seed AnalyticNumberTheory.RiemannZeta
namespace ZeroPulse

lemma little (h : RiemannHypothesis) : ∃ A : ℝ, 0 < A ∧
    ∀ t : ℝ, 10 ≤ t → |MGWLS.Serr t| ≤ A * Real.log t / Real.log (Real.log t) := by
  apply MGWLS.C1
  intro s h₁ h₂ hz
  apply h _ hz
  · rintro ⟨n,rfl⟩
    simp at h₁
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  rintro rfl; simp at h₂

lemma counted {Z : Finset ℝ} {T t A : ℝ} (h : RiemannHypothesis)
    (hd : Data Z A T) (ht : t ≤ T) :
    ZeroWindow.count Z t = MGWLS.Nz t := by
  have hs : Z.filter (fun y => y ≤ t) = positiveOrdinates h t := by
    ext y
    rw [mem_filter,hd.spec,positiveOrdinates_spec,Set.mem_Ioc,ord_pos_iff,mem_criticalStripZeros,
      critPt_re,hit,rho,critPt,mul_comm Complex.I]
    norm_num; grind
  rw [ZeroWindow.count,hs, MGWLS.G1_Nz_eq, ← AM110Proof.ordinates_mass h t]
  apply sum_congr rfl
  intro y _
  rw [mu,rho,mul_comm Complex.I]
  rfl

open Real
def rate (T : ℝ) := log T / log (log T)
lemma log_log_big {x : ℝ} (hx : 100 ≤ x) : 1 ≤ log (log x) := by
  have e : exp 3 = exp 1 ^ 3 := by simp
  have e₁ := Real.exp_one_lt_d9
  have e₂ := pow_le_pow_left₀ (Real.exp_pos _).le e₁.le 3
  have hh : 3 ≤ log x := by rw [Real.le_log_iff_exp_le (by linarith)]; linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith

lemma rate_mono {x T : ℝ} (hx : 100 ≤ x) (ht : x ≤ T) : rate x ≤ rate T := by
  have h₁ := log_log_big hx
  have h₂ := log_log_big (hx.trans ht)
  have h₃ : 0 < log x := Real.log_pos (by linarith)
  have h₄ : log x ≤ log T := Real.log_le_log (by linarith) ht
  have hd : 0 < log T := h₃.trans_le h₄
  have h := Real.log_le_sub_one_of_pos (div_pos hd h₃)
  rw [Real.log_div hd.ne' h₃.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h h₃.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h₃.ne', one_mul] at hh
  unfold rate
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma main_step {x y T : ℝ} (hx : 100 ≤ x) (hxy : x ≤ y) (hy : y ≤ T) :
    y/(2*π)*log (y/(2*π*exp 1)) - x/(2*π)*log (x/(2*π*exp 1)) ≤
      (y-x)/(2*π)*log T := by
  have hx' : 0 < x := by linarith
  have hy' := hx'.trans_le hxy
  have hh := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hy'.ne' hx'.ne'] at hh
  have hh' := mul_le_mul_of_nonneg_right hh hx'.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx'.ne', one_mul] at hh'
  have hv := mul_le_mul_of_nonneg_right (Real.log_le_log hy' hy) (sub_nonneg.mpr hxy)
  have hv' := mul_nonneg (sub_nonneg.mpr hxy) (Real.log_nonneg
    (show 1 ≤ 2*π by linarith [Real.pi_gt_three]))
  rw [Real.log_div hy'.ne' (by positivity),Real.log_div hx'.ne' (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_exp]
  field_simp
  linarith

lemma count_delta {x y T A : ℝ} (hx : 100 ≤ x) (hxy : x ≤ y) (hy : y ≤ T)
    (ha : 0 < A) (h : ∀ t : ℝ, 10 ≤ t → |MGWLS.Serr t| ≤ A*log t/log (log t))
    (hd : y-x ≤ 3/log (log T)) :
    MGWLS.Nz y - MGWLS.Nz x ≤ (3+2*A)*rate T := by
  have e (t : ℝ) (ht : 100 ≤ t) (hT : t ≤ T) : |MGWLS.Serr t| ≤ A * rate T := by
    apply (h t (by linarith)).trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (rate_mono ht hT) ha.le
  have hb : (y-x)/(2*π)*log T ≤ 3*rate T := by
    have he : (y-x)/(2*π) ≤ 3/log (log T) :=
      (div_le_self (sub_nonneg.mpr hxy) (by linarith [pi_gt_three])).trans hd
    apply (mul_le_mul_of_nonneg_right he (Real.log_nonneg (by linarith))).trans_eq
    unfold rate; ring
  have hl := (abs_le.mp (e x hx (hxy.trans hy))).1
  have hu := (abs_le.mp (e y (hx.trans hxy) hy)).2
  unfold MGWLS.Serr at hl hu
  linarith [main_step hx hxy hy]

def Thin (Z : Finset ℝ) (T B : ℝ) : Prop :=
  ∀ U ⊆ Z, (∀ x ∈ U, ∀ y ∈ U, (x-y)*log (log T) ≤ 2) →
    ((∑ y ∈ U, mu y : ℕ):ℝ) ≤ B*rate T

lemma rate_one {T : ℝ} (ht : 100 ≤ T) : 1 ≤ rate T := by
  have h := log_log_big ht
  unfold rate
  apply (one_le_div (by linarith)).mpr
  linarith [Real.log_le_sub_one_of_pos (Real.log_pos (by linarith : 1 < T))]

lemma thin (h : RiemannHypothesis) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {Z : Finset ℝ} {T A : ℝ}, 104 ≤ T → Data Z A T → Thin Z T B := by
  obtain ⟨K,hK,herr⟩ := little h
  have hn : 0 ≤ MGWLS.Nz 104 := by rw [MGWLS.G1_Nz_eq]; positivity
  let B := MGWLS.Nz 104 + (3+2*K)
  have hb : 1 ≤ B := by unfold B; linarith
  refine ⟨B,hb,?_⟩
  intro Z T A ht hz U hu hd
  have hL := log_log_big (by linarith : 100 ≤ T)
  have hr := rate_one (by linarith : 100 ≤ T)
  have hB : B ≤ B*rate T := le_mul_of_one_le_right (by linarith) hr
  push_cast
  rcases U.eq_empty_or_nonempty with h₀|h₀
  · rw [h₀,sum_empty]; linarith
  let y := U.max' h₀
  have hy : y ∈ U := U.max'_mem h₀
  have hyT := ((hz.spec y).mp (hu hy)).2
  have huy : ∀ u ∈ U, u ≤ y := fun u h' => U.le_max' u h'
  by_cases hsmall : y ≤ 104
  · have hs : U ⊆ Z.filter (fun u => u ≤ 104) :=
      fun u h' => mem_filter.mpr ⟨hu h',(huy u h').trans hsmall⟩
    have hh : MGWLS.Nz 104 ≤ B := by unfold B; linarith
    apply le_trans _ (hh.trans hB)
    rw [← counted h hz ht]
    exact sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
  let x := y-3/log (log T)
  have hx : 100 ≤ x := by
    have he := div_le_self (show (0:ℝ)≤3 by norm_num) hL
    unfold x; linarith
  have hx' : x ≤ y := sub_le_self _ (div_nonneg (by norm_num) (by linarith))
  have hs : Disjoint U (Z.filter (fun u => u ≤ x)) := by
    apply disjoint_left.mpr
    intro i hi hi'
    have hf := (mem_filter.mp hi').2
    have hi'' := hd y hy i hi
    have := (div_le_iff₀ (show 0 < log (log T) by linarith)).mp (show 3/log (log T) ≤ y-i by unfold x at hf; linarith)
    linarith
  have hu' : U ∪ Z.filter (fun u => u ≤ x) ⊆ Z.filter (fun u => u ≤ y) := by
    intro i hi
    rcases mem_union.mp hi with h'|h'
    · exact mem_filter.mpr ⟨hu h',huy i h'⟩
    obtain ⟨hi₁,hi₂⟩ := mem_filter.mp h'
    exact mem_filter.mpr ⟨hi₁,hi₂.trans hx'⟩
  have e := count_delta hx hx' hyT hK herr (by unfold x; linarith)
  apply le_trans _ (e.trans (mul_le_mul_of_nonneg_right (by unfold B; linarith) (by linarith)))
  rw [← counted h hz hyT,← counted h hz (hx'.trans hyT),ZeroWindow.count, ZeroWindow.count,
    le_sub_iff_add_le, ← sum_union hs]
  exact sum_le_sum_of_subset_of_nonneg hu' (by intros; positivity)

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset Real ZeroWindow
namespace ZeroPulse

def loss (T g y : ℝ) := min 1 (|g-y| *log T)
def gap (Z : Finset ℝ) (T g : ℝ) := ∏ y ∈ Z.erase g, (loss T g y)^mu y

lemma pack_side {T B g : ℝ} {Z : Finset ℝ} {n D : ℕ} (ht : 104 ≤ T) (hz : Thin Z T B)
    (hn : 12 ≤ (n:ℝ)) (hr : 4*T*log (log T) ≤ n) (hd : B*rate T ≤ D)
    (U : Finset ℝ) (hu : U ⊆ Z) (f : ℝ → ℝ)
    (hf : ∀ x y, |f x - f y| = |x-y|) (ht' : ∀ y ∈ U, |f y-g| ≤ 2*T) :
    ∃ P : ℂ[X], P.natDegree ≤ 2*n*(D*2) ∧ (∀ z, ‖z‖=1 → ‖P.eval z‖ ≤ limit^D) ∧
      (∏ y ∈ U, (loss T g (f y))^mu y) ≤ ‖P.eval 1‖*(limit*(2*log T)^2)^D ∧
      ∀ y ∈ U, (X-C (rot (π/(4*T)*(f y-g))))^mu y ∣ P := by
  have hT : 0 < T := by linarith
  have hL : 1 ≤ log T := by rw [Real.le_log_iff_exp_le hT]; linarith [exp_one_lt_d9]
  have hℓ := log_log_big (by linarith : 100 ≤ T)
  let r := (n:ℝ)/(4*T)
  have hr' : log (log T) ≤ r := by unfold r; rw [le_div_iff₀ (by positivity)]; linarith
  have hr₀ : 0 < r := by linarith
  let s := fun y => r * (f y-g)
  have hs (y : ℝ) (hy : y ∈ U) : |s y| ≤ (n:ℝ)/2 := by
    rw [show s y = r*(f y-g) by rfl,abs_mul,abs_of_pos hr₀]
    apply (mul_le_mul_of_nonneg_left (ht' y hy) hr₀.le).trans_eq
    unfold r; field_simp; norm_num
  let k := fun y => if h : y ∈ U then Classical.choose (place hn (hs y h)) else 0
  have hk (y : ℝ) (hy : y ∈ U) : Place n (k y) (s y) := by
    dsimp [k]; rw [dite_eq_left hy]
    exact Classical.choose_spec (place hn (hs y hy))
  have hq (y : ℝ) (hy : y ∈ U) : ∃ q : Slot n (k y) (log T), q.s = s y ∧ q.w = loss T g (f y) := by
    obtain ⟨_,hc,hd'⟩ := hk y hy
    have hw : loss T g (f y) ≤ 2*log T*|s y| := by
      unfold loss s
      rw [abs_sub_comm g,abs_mul,abs_of_pos hr₀]
      apply (min_le_right _ _).trans
      rw [mul_comm,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      nlinarith
    refine ⟨⟨s y,loss T g (f y),hc,fun h' => ⟨(hd' h').1,(hd' h').2,hw⟩,
      le_min zero_le_one (mul_nonneg (abs_nonneg _) (by linarith)), min_le_left _ _⟩,rfl,rfl⟩
  have hc (j : ℕ) (_hj : j ∈ range (2*n)) : ∑ y ∈ U with k y = j, mu y ≤ D := by
    let W := U.filter fun y => k y = j
    have he (y) (hy : y ∈ W) : |s y-c n j| ≤ 3/4 := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
      rw [← h₂]; exact (hk _ h₁).2.1
    suffices h : ∀ x ∈ W, ∀ y ∈ W, (x-y)*log (log T) ≤ 2 by
      exact_mod_cast (hz W ((filter_subset ..).trans hu) h).trans hd
    intro x hx y hy
    have hxy : |s x-s y| ≤ 3/4+3/4 := by
      rw [← sub_sub_sub_cancel_right (s x) (s y) (c n j)]
      exact (abs_sub _ _).trans (add_le_add (he x hx) (he y hy))
    unfold s at hxy
    rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos hr₀,hf] at hxy
    apply (mul_le_mul (le_abs_self _) hr' (by linarith) (abs_nonneg _)).trans
    linarith
  obtain ⟨P,h₁,h₂,h₃,h₄⟩ := pack hn hL U k mu s (fun y => loss T g (f y))
    (fun y hy => (hk _ hy).1) hq hc
  refine ⟨P,h₁,h₂,h₃,fun y hy => ?_⟩
  have he : atom n (s y) = rot (π/(4*T)*(f y-g)) := by
    have hn' : 0 < (n:ℝ) := by linarith
    unfold atom s r
    congr 1; field_simp
  rw [← he]; exact h₄ y hy

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset Real ZeroWindow
namespace ZeroPulse

def Roots (P : ℂ[X]) (Z : Finset ℝ) (g δ : ℝ) : Prop :=
  (∀ y ∈ Z.erase g, (X-C (rot (δ*(y-g))))^mu y ∣ P) ∧
  (∀ y ∈ Z, (X-C (rot (δ*(-y-g))))^mu y ∣ P)

lemma both_sides {T B g A : ℝ} {Z : Finset ℝ} {n D : ℕ} (ht : 104 ≤ T)
    (hz : Thin Z T B) (hZ : Data Z A T) (hg : g ∈ Z) (hg' : T/2 ≤ g)
    (hn : 12 ≤ (n:ℝ)) (hr : 4*T*log (log T) ≤ n) (hd : B*rate T ≤ D) :
    ∃ P : ℂ[X], P.natDegree ≤ 8*n*D ∧ (∀ z, ‖z‖=1 → ‖P.eval z‖ ≤ (limit^D)^2) ∧
      gap Z T g ≤ ‖P.eval 1‖*((limit*(2*log T)^2)^D)^2 ∧ Roots P Z g (π/(4*T)) := by
  have hT := ((hZ.spec g).mp hg).2
  have hl : 1 ≤ log T := by rw [Real.le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  have hh (y) (hy : y ∈ Z) : 0 < y ∧ y ≤ T :=
    ⟨((hZ.spec y).mp hy).1.1,((hZ.spec y).mp hy).2⟩
  obtain ⟨p,h₁,h₂,h₃,h₄⟩ := pack_side (g:=g) ht hz hn hr hd (Z.erase g) (erase_subset _ _)
    (fun y => y) (fun _ _ => rfl) (by
      intro y hy; obtain ⟨_,_⟩ := hh y (mem_of_mem_erase hy); rw [abs_le]; constructor <;> linarith)
  obtain ⟨q,k₁,k₂,k₃,k₄⟩ := pack_side (g:=g) ht hz hn hr hd Z (by exact Subset.rfl)
    (fun y => -y) (by intro x y; rw [show -x - -y = -(x-y) by ring,abs_neg]) (by
      intro y hy; obtain ⟨_,_⟩ := hh y hy; rw [abs_le]; constructor <;> linarith)
  have hq : (∏ y ∈ Z, loss T g (-y)^mu y) = 1 := by
    apply prod_eq_one
    intro y hy
    have he : 1 ≤ |g - -y| := by linarith [(hh _ hy).1,le_abs_self (g - -y)]
    rw [loss,min_eq_left (one_le_mul_of_one_le_of_one_le he hl),one_pow]
  rw [hq] at k₃
  refine ⟨p*q, natDegree_mul_le.trans (by nlinarith),?_,?_,?_,?_⟩
  · intro z hz'
    rw [eval_mul,norm_mul,sq]
    exact mul_le_mul (h₂ z hz') (k₂ z hz') (norm_nonneg _) ((norm_nonneg _).trans (h₂ z hz'))
  · rw [eval_mul,norm_mul,sq ((limit*(2*log T)^2)^D),mul_mul_mul_comm]
    exact h₃.trans (le_mul_of_one_le_right (by unfold limit; positivity) k₃)
  · exact fun y hy => dvd_mul_of_dvd_left (h₄ y hy) _
  · exact fun y hy => dvd_mul_of_dvd_right (k₄ y hy) _

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset Real ZeroWindow
namespace ZeroPulse

lemma coeff_le {P : ℂ[X]} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ B) (i : ℕ) : ‖P.coeff i‖ ≤ B := by
  by_cases hi : i ∈ P.support
  · have hh : ∑ j ∈ P.support, ‖P.coeff j‖^2 ≤ B^2 := by
      rw [P.sum_sq_norm_coeff_eq_circleAverage]
      apply Real.circleAverage_mono_on_of_le_circle ((P.continuous.norm.pow 2).continuousOn.circleIntegrable')
      intro z hz
      exact pow_le_pow_left₀ (norm_nonneg _) (h z (by simpa [Metric.mem_sphere] using hz)) 2
    have hh' : ‖P.coeff i‖^2 ≤ B^2 :=
      (single_le_sum (f := fun j => ‖P.coeff j‖^2) (fun _ _ => sq_nonneg _) hi).trans hh
    exact (sq_le_sq₀ (norm_nonneg _) hb).mp hh'
  simp only [Polynomial.mem_support_iff,not_not] at hi
  simpa [hi] using hb

lemma moment_zero {P : ℂ[X]} {m k N : ℕ} {z : ℂ} (hp : P.natDegree < N)
    (hN : 1 < N) (hd : (X-C z)^m ∣ P) (hk : k < m) :
    ∑ i ∈ range N, P.coeff i * (i:ℂ)^k * z^i = 0 := by
  induction k generalizing P m with
  | zero =>
    simp only [pow_zero,mul_one,← eval_eq_sum_range' hp]
    obtain ⟨Q,hQ⟩ := dvd_trans (show X-C z ∣ (X-C z)^m from dvd_pow_self _ (by omega)) hd
    rw [hQ]; simp
  | succ k ih =>
    let Q := X * derivative P
    have hq : Q.natDegree < N := by
      unfold Q
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_X]; have := natDegree_derivative_le P; omega
    have hq' : (X-C z)^(m-1) ∣ Q := by
      obtain ⟨F,hF⟩ := hd
      unfold Q
      rw [hF, derivative_mul, derivative_pow]
      apply dvd_mul_of_dvd_right
      apply dvd_add
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    apply Eq.trans _ (ih hq hq' (by omega))
    apply sum_congr rfl
    intro i _
    have he : Q.coeff i = P.coeff i * i := by
      cases i with
      | zero => simp [Q]
      | succ i => unfold Q; rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]
    rw [he,pow_succ]; ring

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset Real ZeroWindow MeasureTheory
namespace ZeroPulse

def bell (R : ℝ) (h : 0 < R) : ContDiffBump (0:ℝ) := ⟨R,2*R,h,by linarith⟩
variable {R : ℝ} (h : 0 < R)
lemma bell_one {x : ℝ} (hx : |x| ≤ R) : bell R h x = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rwa [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
lemma bell_zero {x : ℝ} (hx : 2*R ≤ |x|) : bell R h x = 0 := by
  apply ContDiffBump.zero_of_le_dist
  rwa [dist_zero_right,Real.norm_eq_abs]
lemma bell_mass : 2*R ≤ (∫ x : ℝ, bell R h x) ∧ (∫ x : ℝ, bell R h x) ≤ 4*R := by
  have h₁ := (bell R h).measure_closedBall_le_integral (μ:=volume)
  have h₂ := (bell R h).integral_le_measure_closedBall (μ:=volume)
  rw [Real.closedBall_eq_Icc,Real.volume_real_Icc] at h₁ h₂
  change max (0+R-(0-R)) 0 ≤ _ at h₁
  change _ ≤ max (0+2*R-(0-2*R)) 0 at h₂
  rw [max_eq_left (by linarith : (0:ℝ) ≤ 0+2*R-(0-2*R))] at h₂
  constructor <;> linarith [le_max_left (0+R-(0-R)) 0]

lemma smooth_bell (l : ℕ) : ContDiff ℝ l (fun x : ℝ => bell R h x) :=
  (bell R h).contDiff (n:=(l:ℕ∞))

lemma bell_int {f : ℝ → ℂ} (hf : Continuous f) (u : ℝ) :
    Integrable (fun x : ℝ => f x * (bell R h (x-u) : ℂ)) := by
  have hc : Continuous (fun x : ℝ => bell R h x) := (smooth_bell h 0).continuous
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  apply HasCompactSupport.intro (isCompact_closedBall u (2*R))
  intro x hx
  rw [Metric.mem_closedBall,Real.dist_eq] at hx
  rw [bell_zero h (lt_of_not_ge hx).le, Complex.ofReal_zero,mul_zero]

lemma moved {ι : Type} (s : Finset ι) (a : ι → ℂ) (t : ι → ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ x : ℝ, f x * ∑ i ∈ s, a i * (bell R h (x-t i) : ℂ)) =
      ∫ x : ℝ, (∑ i ∈ s, a i * f (x+t i)) * (bell R h x : ℂ) := by
  have ha (i : ι) (_ : i ∈ s) : Integrable (fun x => a i * (f x * (bell R h (x - t i) : ℂ))) :=
    (bell_int h hf (t i)).const_mul _
  have hb (i : ι) (_ : i ∈ s) :
      Integrable (fun x => a i * f (x+t i) * (bell R h x : ℂ)) := by
    have hc : Continuous (fun x => a i * f (x+t i)) := by fun_prop
    simpa only [sub_zero] using bell_int h hc 0
  simp_rw [mul_sum, sum_mul, mul_left_comm (f _) (a _)]
  rw [integral_finsetSum _ ha, integral_finsetSum _ hb]
  apply sum_congr rfl
  intro i _
  rw [← integral_add_right_eq_self (fun x => a i * (f x * (bell R h (x - t i) : ℂ))) (t i)]
  simp only [add_sub_cancel_right,mul_assoc]

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset ZeroWindow MeasureTheory
namespace ZeroPulse

def ray (y : ℝ) (k : ℕ) (x : ℝ) : ℂ := (x:ℂ)^k * rot (y*x)
lemma ray_eq (y : ℝ) (k : ℕ) (x : ℝ) : ray y k x = Atoms.mode y k x := by
  unfold ray rot Atoms.mode phase; rw [mul_comm _ Complex.I]
def scan (F : ℝ → ℂ) (y : ℝ) (k : ℕ) := ∫ x : ℝ, ray y k x * F x
lemma J_eq (f : ℝ → ℝ) (y : ℝ) (k : ℕ) : J f y k = scan (fun x => f x) y k := by
  simp only [J,scan,ray_eq,Atoms.mode,phase]
lemma ray_cont (y : ℝ) (k : ℕ) : Continuous (ray y k) := by unfold ray rot; fun_prop
lemma rot_nat (t : ℝ) (i : ℕ) : rot (t*i) = rot t^i := by
  unfold rot; rw [← Complex.exp_nat_mul]; push_cast; congr 1; ring
lemma off_phase (δ y x : ℝ) (k i : ℕ) :
    ray y k (x+δ*i) = ((x:ℂ)+(δ:ℂ)*i)^k * rot (y*x) * rot (δ*y)^i := by
  unfold ray
  rw [show y*(x+δ*i) = y*x+δ*y*i by ring,rot_add,rot_nat]
  push_cast; ring
lemma pulse_sum {P : ℂ[X]} {m k N : ℕ} {y δ : ℝ} (hp : P.natDegree < N)
    (hN : 1 < N) (hd : (X-C (rot (δ*y)))^m ∣ P) (hk : k < m) (x : ℝ) :
    ∑ i ∈ range N, P.coeff i * ray y k (x+δ*i) = 0 := by
  let z := rot (δ*y)
  have hh (i : ℕ) : P.coeff i * ray y k (x+δ*i) =
      ∑ l ∈ range (k+1), ((δ:ℂ)^l * (x:ℂ)^(k-l) * (k.choose l : ℂ) * rot (y*x)) *
        (P.coeff i * (i:ℂ)^l * z^i) := by
    rw [off_phase,add_comm (x:ℂ), add_pow,sum_mul,sum_mul,mul_sum]
    apply sum_congr rfl
    intro l _
    rw [mul_pow]; unfold z; ring
  simp_rw [hh]
  rw [sum_comm]
  apply sum_eq_zero
  intro l hl
  rw [← mul_sum]; unfold z; rw [moment_zero hp hN hd (show l < m by have := mem_range.mp hl; omega),mul_zero]

def pulse (P : ℂ[X]) (N : ℕ) (δ g : ℝ) (x : ℝ) : ℂ :=
  rot (-g*x) * ∑ i ∈ range N, P.coeff i * (bell 1 zero_lt_one (x-δ*i) : ℂ)
lemma scan_pulse (P : ℂ[X]) (N : ℕ) (δ g y : ℝ) (k : ℕ) :
    scan (pulse P N δ g) y k =
      ∫ x : ℝ, (∑ i ∈ range N, P.coeff i * ray (y-g) k (x+δ*i)) * (bell 1 zero_lt_one x : ℂ) := by
  rw [← moved zero_lt_one (range N) P.coeff (fun i => δ*i) (ray (y-g) k) (ray_cont ..)]
  unfold scan pulse
  have he (x : ℝ) : ray y k x * rot (-g*x) = ray (y-g) k x := by
    unfold ray; rw [mul_assoc,← rot_add,show y*x+-g*x=(y-g)*x by ring]
  simp only [← mul_assoc,he]
lemma scan_pulse_main {P : ℂ[X]} {N : ℕ} (hp : P.natDegree < N) (δ g : ℝ) :
    scan (pulse P N δ g) g 0 = P.eval 1 * ((∫ x : ℝ, bell 1 zero_lt_one x : ℝ):ℂ) := by
  rw [scan_pulse,eval_eq_sum_range' hp,← integral_complex_ofReal,← integral_const_mul]
  simp only [sub_self,ray,pow_zero,zero_mul,rot_zero,one_pow,mul_one]

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset ZeroWindow MeasureTheory
namespace ZeroPulse

structure Local {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E) (R : ℝ) : Prop where
  smooth : ∀ l : ℕ, ContDiff ℝ l F
  vanish : ∀ x, R < |x| → F x = 0
variable {R : ℝ}
lemma Local.int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (h : Local F R) : Integrable F := by
  apply (h.smooth 0).continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall 0 R)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hx
  exact h.vanish _ (lt_of_not_ge hx)
lemma Local.ray_int {F : ℝ → ℂ} (h : Local F R) (y : ℝ) (k : ℕ) :
    Integrable (fun x => ray y k x * F x) := by
  apply Continuous.integrable_of_hasCompactSupport ((ray_cont _ _).mul (h.smooth 0).continuous)
  apply HasCompactSupport.intro (isCompact_closedBall 0 R)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hx
  simp [h.vanish _ (lt_of_not_ge hx)]
lemma Local.lift {f : ℝ → ℝ} (h : Local f R) : Local (fun x => (f x:ℂ)) R := by
  exact ⟨fun l => Complex.ofRealCLM.contDiff.comp (h.smooth l),fun x hx => by simp [h.vanish x hx]⟩
lemma Local.flip {f : ℝ → ℝ} (h : Local f R) : Local (fun x => f (-x)) R := by
  exact ⟨fun l => (h.smooth l).comp (contDiff_id.neg),fun x hx => h.vanish _ (by rwa [abs_neg])⟩
def realPart (a : ℂ) (F : ℝ → ℂ) (x : ℝ) := 2*(a*F x).re
def addFlip (f : ℝ → ℝ) (x : ℝ) := f x + f (-x)
lemma Local.real {F : ℝ → ℂ} (h : Local F R) (a : ℂ) : Local (realPart a F) R := by
  refine ⟨fun l => contDiff_const.mul (Complex.reCLM.contDiff.comp
    ((contDiff_const (c:=a)).mul (h.smooth l))),fun x hx => ?_⟩
  simp [realPart,h.vanish _ hx]
lemma Local.even {f : ℝ → ℝ} (h : Local f R) : Local (addFlip f) R := by
  exact ⟨fun l => (h.smooth l).add (h.flip.smooth l),fun x hx => by
    simp [addFlip,h.vanish _ hx,h.vanish (-x) (by rwa [abs_neg])]⟩

lemma conj_ray (y : ℝ) (k : ℕ) (x : ℝ) : conj (ray (-y) k x) = ray y k x := by
  simp [ray,neg_mul,rot_neg]
lemma J_real {F : ℝ → ℂ} (h : Local F R) (a : ℂ) (y : ℝ) (k : ℕ) :
    J (realPart a F) y k = a*scan F y k + conj (a*scan F (-y) k) := by
  have hi : Integrable (fun x => conj (a*(ray (-y) k x * F x))) := by
    have hc := (h.smooth 0).continuous
    have hd := ray_cont (-y) k
    apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
    apply HasCompactSupport.intro (isCompact_closedBall 0 R)
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hx
    simp [h.vanish _ (lt_of_not_ge hx)]
  rw [J_eq]; unfold scan
  rw [← integral_const_mul,← integral_const_mul,← integral_conj,
    ← integral_add ((h.ray_int y k).const_mul a) hi]
  congr 1; funext x
  simp only [realPart,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.re_eq_add_conj,map_mul,
    conj_ray]
  ring
lemma J_flip {f : ℝ → ℝ} (h : Local f R) (y : ℝ) (k : ℕ) :
    J (addFlip f) y k = J f y k + (-1:ℂ)^k * J f (-y) k := by
  rw [J_eq,J_eq,J_eq]
  unfold scan addFlip
  simp_rw [Complex.ofReal_add,mul_add]
  rw [integral_add (h.lift.ray_int y k) (h.flip.lift.ray_int y k),← integral_const_mul]
  congr 1
  rw [← integral_neg_eq_self (fun x => ray y k x * (f (-x):ℂ)) volume]
  simp only [neg_neg,ray,Complex.ofReal_neg,mul_neg,neg_mul]
  congr 1; funext x; rw [show -(x:ℂ) = -1*x by ring,mul_pow]; ring

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset ZeroWindow MeasureTheory
namespace ZeroPulse

def orient (z : ℂ) := rot (-(Complex.arg z))
lemma orient_mul (z : ℂ) : orient z * z = (‖z‖:ℂ) := by
  have hh : (‖z‖:ℂ) * rot z.arg = z := Complex.norm_mul_exp_arg_mul_I _
  calc
    _ = rot (-z.arg) * ((‖z‖:ℂ) * rot z.arg) := by rw [hh]; rfl
    _ = _ := by rw [mul_left_comm,← rot_add,neg_add_cancel,rot_zero,mul_one]

lemma pulse_local (P : ℂ[X]) (N : ℕ) (δ g : ℝ) (hδ : 0 ≤ δ) :
    Local (pulse P N δ g) (2+δ*N) := by
  constructor
  · intro l
    unfold pulse rot
    apply ContDiff.mul
    · have hc : ContDiff ℝ l (fun x : ℝ => ((-g*x:ℝ):ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
      fun_prop
    apply ContDiff.sum
    intro i _
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((smooth_bell zero_lt_one l).comp (contDiff_id.sub contDiff_const)))
  intro x hx
  unfold pulse
  rw [sum_eq_zero, mul_zero]
  intro i hi
  have hix : (i:ℝ) ≤ N := by exact_mod_cast (mem_range.mp hi).le
  have hb : 2*1 ≤ |x-δ*i| := by
    have hh := abs_sub_abs_le_abs_sub x (δ*i)
    rw [abs_of_nonneg (by positivity : 0 ≤ δ*i)] at hh
    linarith [mul_le_mul_of_nonneg_left hix hδ]
  rw [bell_zero zero_lt_one hb,Complex.ofReal_zero,mul_zero]

def signal (P : ℂ[X]) (N : ℕ) (δ g : ℝ) :=
  addFlip (realPart (orient (P.eval 1)) (pulse P N δ g))

lemma signal_bound {P : ℂ[X]} {B : ℝ} (hb : 0 ≤ B)
    (hp : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ B) (N : ℕ) (δ g x : ℝ) :
    |signal P N δ g x| ≤ 4*N*B := by
  have he (u : ℝ) : |realPart (orient (P.eval 1)) (pulse P N δ g) u| ≤ 2*((N:ℝ)*B) := by
    unfold realPart
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,orient,rot_norm,one_mul,pulse,norm_mul,rot_norm,one_mul]
    apply (norm_sum_le _ _).trans
    have h (i : ℕ) (_ : i ∈ range N) :
        ‖P.coeff i * (bell 1 zero_lt_one (u-δ*i) : ℂ)‖ ≤ B := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bell _ zero_lt_one).nonneg]
      exact (mul_le_of_le_one_right (norm_nonneg _) (bell _ zero_lt_one).le_one).trans (coeff_le hb hp i)
    simpa using sum_le_sum h
  apply (abs_add_le _ _).trans
  linarith [he x,he (-x)]

lemma scan_pulse_vanish {P : ℂ[X]} {m k N : ℕ} {δ g y : ℝ} (hp : P.natDegree < N)
    (hN : 1 < N) (h : (X-C (rot (δ*(y-g))))^m ∣ P) (hk : k < m) :
    scan (pulse P N δ g) y k = 0 := by
  rw [scan_pulse]
  simp only [pulse_sum hp hN h hk,zero_mul,integral_zero]

lemma signal_kill {P : ℂ[X]} {N : ℕ} {δ g y : ℝ} {Z : Finset ℝ} (hp : P.natDegree < N)
    (hN : 1 < N) (hδ : 0 ≤ δ) (h : Roots P Z g δ) (hy : y ∈ Z.erase g)
    (k : ℕ) (hk : k < mu y) : J (signal P N δ g) y k = 0 := by
  have hl := pulse_local P N δ g hδ
  have h₁ := scan_pulse_vanish hp hN (h.1 y hy) hk
  have h₂ := scan_pulse_vanish hp hN (h.2 y (mem_of_mem_erase hy)) hk
  rw [signal,J_flip (hl.real _),J_real hl,J_real hl,neg_neg,h₁,h₂]
  simp

lemma signal_peak {P : ℂ[X]} {N : ℕ} {δ g : ℝ} {Z : Finset ℝ} (hp : P.natDegree < N)
    (hN : 1 < N) (hδ : 0 ≤ δ) (h : Roots P Z g δ) (hg : g ∈ Z) (hm : 0 < mu g) :
    ‖P.eval 1‖ ≤ ‖J (signal P N δ g) g 0‖ := by
  have hl := pulse_local P N δ g hδ
  have h₂ := scan_pulse_vanish hp hN (h.2 g hg) hm
  rw [signal,J_flip (hl.real _),J_real hl,J_real hl,neg_neg,h₂,scan_pulse_main hp,
    ← mul_assoc,orient_mul]
  simp only [mul_zero,map_zero,zero_add,add_zero,pow_zero,one_mul,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  nlinarith [(bell_mass zero_lt_one).1,norm_nonneg (P.eval 1)]

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset ZeroWindow MeasureTheory
namespace ZeroPulse

def AtomsReady (Z : Finset ℝ) (L : ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (a t : ι → ℝ),
    (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ (∀ i, |t i| ≤ L) ∧
    ∀ y ∈ Z, ∀ k < mu y, (∑ i, a i * coord y k (t i)) = 0

/- The separating-test argument here is adapted from the accepted
   Conjectures.TriangleLogSaving.Zb01.Closure (ZeroWindow.established).
   Keep the atoms before smoothing so that the plateau width is free. -/
lemma supply (h : RiemannHypothesis) :
    ∃ A T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ Z, Data Z A T ∧ AtomsReady Z (Real.log T) := by
  obtain ⟨A,ha,hz⟩ := tables h
  obtain ⟨B,_,hex⟩ := exclude_positive
  obtain ⟨T₀,_,hT⟩ := large_threshold ha B
  refine ⟨A,T₀,fun T ht => ?_⟩
  obtain ⟨hb,hl⟩ := hT T ht
  obtain ⟨Z,hd⟩ := hz T
  refine ⟨Z,hd,?_⟩
  obtain ⟨n,p,b,q,hc⟩ := choose_grid hd hl
  obtain ⟨P,hcov,hm⟩ := matched_grid hd hl.tpos hc.npos hc.capacity
  apply Atoms.weights
  intro u
  have ht' := hl.tpos
  have hlog : 0 < Real.log T := by linarith [hl.log_ge]
  have hα : 0 < T/(π*Real.log T) := by positivity
  have hπ := div_pos Real.pi_pos ht'
  obtain ⟨hu,hs,hi,h₀,hui,huz⟩ := signal_data (b:=b) hd hπ hα hcov u
  have hh := ZeroWindow.shift_bound hm (by positivity) hπ hα hc.qeq hc.width hc.bound_p
    hc.small hc.cost hu hi h₀
  obtain ⟨x,hx,hxu⟩ := hex T b (test u) hb ht' hl.log_ge hc.bpos hc.inner hu hs hui huz hi hh
  exact ⟨x,by linarith [hl.log_ge],hxu⟩

variable {ι : Type} [Fintype ι] {R L : ℝ} (h : 0 < R)
def sleeve (a t : ι → ℝ) (x : ℝ) := ∑ i, a i * bell R h (x-t i)
lemma sleeve_neg (a t : ι → ℝ) (x : ℝ) : sleeve h a t (-x) = sleeve h a (-t) x := by
  apply sum_congr rfl
  intro i _
  rw [Pi.neg_apply,show -x-t i = -(x - -t i) by ring, ContDiffBump.neg]

lemma sleeve_local {a t : ι → ℝ} (ht : ∀ i, |t i| ≤ L) (hl : L ≤ R) :
    Local (sleeve h a t) (3*R) := by
  constructor
  · intro l
    unfold sleeve
    exact ContDiff.sum fun _ _ => contDiff_const.mul
      ((smooth_bell h l).comp (contDiff_id.sub contDiff_const))
  intro x hx
  apply sum_eq_zero
  intro i _
  rw [bell_zero h (by linarith [ht i,abs_sub_abs_le_abs_sub x (t i)] : 2*R ≤ |x-t i|),mul_zero]

lemma sleeve_mass {a t : ι → ℝ} (ha : ∑ i, a i = 1) :
    (∫ x, sleeve h a t x) = ∫ x : ℝ, bell R h x := by
  unfold sleeve
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_sub_right_eq_self]
    rw [← sum_mul,ha,one_mul]
  · exact fun i _ => (((bell R h).integrable).comp_sub_right (t i)).const_mul _

lemma sleeve_flat {a t : ι → ℝ} (ha : ∑ i, a i = 1) (ht : ∀ i, |t i| ≤ L)
    {x : ℝ} (hx : |x|+L ≤ R) : sleeve h a t x = 1 := by
  apply Eq.trans _ ha
  apply sum_congr rfl
  intro i _
  rw [bell_one h (by linarith [ht i,abs_sub x (t i)] : |x-t i| ≤ R),mul_one]

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset ZeroWindow MeasureTheory
namespace ZeroPulse
variable {ι : Type} [Fintype ι] {R L : ℝ} (h : 0 < R)
def feed (a t : ι → ℝ) (y : ℝ) (k : ℕ) (x : ℝ) :=
  ∑ i, (a i:ℂ) * ray y k (x+t i)

lemma feed_int (a t : ι → ℝ) (y : ℝ) (k : ℕ) :
    Integrable (fun x => feed a t y k x * (bell R h x : ℂ)) := by
  have hc : Continuous (feed a t y k) := by
    have hc := ray_cont y k
    unfold feed; fun_prop
  simpa only [sub_zero] using bell_int h hc 0

lemma sleeve_J (a t : ι → ℝ) (y : ℝ) (k : ℕ) :
    J (sleeve h a t) y k = ∫ x : ℝ, feed a t y k x * (bell R h x : ℂ) := by
  rw [J_eq]
  unfold scan sleeve
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  exact moved h univ (fun i => (a i:ℂ)) t _ (ray_cont ..)

lemma J_pair {f g : ℝ → ℝ} {S : ℝ} (hf : Local f R) (hg : Local g S)
    (y : ℝ) (k : ℕ) : J (fun x => f x + g x) y k = J f y k + J g y k := by
  simp only [J_eq,scan,Complex.ofReal_add,mul_add]
  exact integral_add (hf.lift.ray_int y k) (hg.lift.ray_int y k)

lemma sleeve_vanish {a t : ι → ℝ} {y : ℝ} (ht : ∀ i, |t i| ≤ L) (hl : L ≤ R)
    (hz : ∀ j < mu y, (∑ i, a i * coord y j (t i)) = 0) (k : ℕ) (hk : k < mu y) :
    J (addFlip (sleeve h a t)) y k = 0 := by
  have hf (x : ℝ) : feed a t y k x + feed a (-t) y k x = 0 := by
    simpa only [feed,ray_eq,Pi.neg_apply,Atoms.sample,mul_add,sum_add_distrib] using
      Atoms.sample_zero hz hk x
  have hs := sleeve_local (a:=a) h ht hl
  unfold addFlip
  rw [J_pair hs hs.flip,show (fun x => sleeve h a t (-x)) = sleeve h a (-t)
    from funext (sleeve_neg h _ _),sleeve_J,sleeve_J,
    ← integral_add (feed_int h _ _ _ _) (feed_int h _ _ _ _)]
  simp only [← add_mul,hf,zero_mul,integral_zero]

structure Blanket (Z : Finset ℝ) (R L : ℝ) (W : ℝ → ℝ) : Prop where
  reg : Local W (3*R)
  even : sym W
  pos : ∀ x, 0 ≤ W x
  flat : ∀ x, |x|+L ≤ R → W x = 2
  lo : 0 < ∫ x, W x
  hi : (∫ x, W x) ≤ 8*R
  zero : ∀ y ∈ Z, ∀ k < mu y, J W y k = 0

lemma blanket {Z : Finset ℝ} (ha : AtomsReady Z L) (hl : L ≤ R) (hr : 0 < R) :
    ∃ W, Blanket Z R L W := by
  obtain ⟨ι,inst,a,t,h₁,h₂,h₃,h₄⟩ := ha
  have hs := sleeve_local (a:=a) hr h₃ hl
  have hp (x) : 0 ≤ sleeve hr a t x := sum_nonneg fun i _ =>
    mul_nonneg (h₁ i) (bell R hr).nonneg
  have hm : (∫ x, addFlip (sleeve hr a t) x) = 2 * (∫ x, bell R hr x) := by
    unfold addFlip
    rw [integral_add hs.int hs.flip.int, integral_neg_eq_self, sleeve_mass hr h₂, two_mul]
  refine ⟨_,hs.even,fun x => by simp [addFlip,add_comm],fun x => add_nonneg (hp x) (hp (-x)),
    ?_,?_,?_,fun y hy => sleeve_vanish hr h₃ hl (h₄ y hy)⟩
  · intro x hx
    rw [addFlip,sleeve_flat hr h₂ h₃ hx,sleeve_flat hr h₂ h₃ (by rwa [abs_neg])]
    norm_num
  · linarith [(bell_mass hr).1]
  · linarith [(bell_mass hr).2]

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset ZeroWindow MeasureTheory
namespace ZeroPulse

lemma J_const (f : ℝ → ℝ) (t y : ℝ) (k : ℕ) :
    J (fun x => t * f x) y k = (t:ℂ) * J f y k := by
  rw [J_eq,J_eq]
  unfold scan
  simp_rw [Complex.ofReal_mul,mul_left_comm (ray y k _) (t:ℂ),integral_const_mul]

lemma normalize {Z : Finset ℝ} {R L S M g w : ℝ} {W F : ℝ → ℝ}
    (hb : Blanket Z R L W) (hR : 0 < R) (hM : 0 < M)
    (hs : S+L ≤ R) (hl : 0 ≤ L) (hw : 6*R ≤ w)
    (hf : Local F S) (he : sym F) (hm : ∀ x, |F x| ≤ M) (hg : g ∈ Z) (hgm : 0 < mu g)
    (hz : ∀ y ∈ Z.erase g, ∀ k < mu y, J F y k = 0) :
    ∃ f, win f w ∧ (∀ y ∈ Z.erase g, ∀ k < mu y, J f y k = 0) ∧
      ‖J F g 0‖ ≤ ‖J f g 0‖ * (16*M*R) := by
  let H := fun x => M*W x + F x
  have h₀ : Local (fun x => M*W x) (3*R) :=
    ⟨fun l => contDiff_const.mul (hb.reg.smooth l),fun x hx => by rw [hb.reg.vanish x hx,mul_zero]⟩
  have hreg : Local H (3*R) := by
    refine ⟨fun l => (h₀.smooth l).add (hf.smooth l),fun x hx => ?_⟩
    unfold H; rw [hb.reg.vanish x hx,hf.vanish x (by linarith),mul_zero,add_zero]
  have hh (x : ℝ) : M/2*W x ≤ H x ∧ H x ≤ 2*M*W x := by
    have hx := hb.pos x
    unfold H
    by_cases ht : S < |x|
    · rw [hf.vanish x ht]
      constructor <;> nlinarith
    rw [hb.flat x (by linarith)]
    constructor <;> linarith [(abs_le.mp (hm x)).1,(abs_le.mp (hm x)).2]
  let d := ∫ x, H x
  have hd : 0 < d := by
    have h := integral_mono (hb.reg.int.const_mul (M/2)) hreg.int (fun x => (hh x).1)
    rw [integral_const_mul] at h
    exact (mul_pos (by positivity) hb.lo).trans_le h
  have hd' : d ≤ 16*M*R := by
    have h := integral_mono hreg.int (hb.reg.int.const_mul (2*M)) (fun x => (hh x).2)
    rw [integral_const_mul] at h
    apply h.trans
    nlinarith [mul_le_mul_of_nonneg_left hb.hi hM.le]
  let f := fun x => d⁻¹*H x
  have hJ (y : ℝ) (hy : y ∈ Z) (k : ℕ) (hk : k < mu y) :
      J f y k = (d⁻¹:ℝ)*J F y k := by
    unfold f H
    rw [J_const,J_pair h₀ hf,J_const,hb.zero y hy k hk,mul_zero,zero_add]
  refine ⟨f,⟨fun l => contDiff_const.mul (hreg.smooth l),?_,⟨?_,hreg.int.const_mul _,?_⟩,?_⟩,?_,?_⟩
  · intro x; unfold f H; rw [he x,hb.even x]
  · intro x
    exact mul_nonneg (by positivity) ((mul_nonneg (by positivity) (hb.pos x)).trans (hh x).1)
  · unfold f; rw [integral_const_mul]; exact inv_mul_cancel₀ hd.ne'
  · intro x hx; unfold f; rw [hreg.vanish x (by linarith),mul_zero]
  · intro y hy k hk
    rw [hJ y (mem_of_mem_erase hy) k hk,hz y hy k hk,mul_zero]
  · apply le_trans _ (mul_le_mul_of_nonneg_left hd' (norm_nonneg _))
    rw [hJ g hg 0 hgm,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd),mul_comm _ ‖J F g 0‖,mul_assoc,inv_mul_cancel₀ hd.ne',mul_one]

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset ZeroWindow MeasureTheory Real
namespace ZeroPulse

lemma limit_pos : 0 < limit := by unfold limit; positivity

lemma exp_bound {L : ℝ} (hl : 1 ≤ log L) (hp : 0 < L) :
    limit ≤ exp (54*log L) ∧ limit*(2*L)^2 ≤ exp (54*log L) := by
  have ha : exp 24 + 1 ≤ exp 25 := by
    rw [show (25:ℝ) = 24+1 by norm_num,exp_add]
    nlinarith [Real.add_one_le_exp 24,Real.add_one_le_exp 1]
  have hb : limit ≤ exp 50 := by
    rw [show (50:ℝ) = ((2:ℕ):ℝ)*25 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) ha _
  have hc : 2*L ≤ exp (2*log L) := by
    apply le_trans _ (exp_le_exp.mpr (show 1+log L ≤ 2*log L by linarith))
    rw [exp_add,exp_log hp]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) hp.le
  refine ⟨hb.trans (exp_le_exp.mpr (by linarith)),?_⟩
  apply (mul_le_mul hb (pow_le_pow_left₀ (by positivity) hc 2) (sq_nonneg _) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast; linarith

lemma cost_ok {T B R : ℝ} {N D : ℕ} (ht : 104 ≤ T) (_hB : 1 ≤ B)
    (hd : (D:ℝ) ≤ 2*B*rate T) (hn : (N:ℝ) ≤ T^3) (hr : 0 < R) (hr' : R ≤ T^2) :
    (16*(4*(N:ℝ)*(limit^D)^2)*R) * ((limit*(2*log T)^2)^D)^2 ≤ T^(6+432*B) := by
  have hT : 0 < T := by linarith
  have hℓ := log_log_big (by linarith : 100 ≤ T)
  have hL := Real.log_pos (by linarith : 1 < T)
  have hℓ' : 0 < log (log T) := by linarith
  have hh (q : ℝ) (hq : 0 ≤ q) (hb : q ≤ exp (54*log (log T))) :
      (q^D)^2 ≤ exp (216*B*log T) := by
    apply (pow_le_pow_left₀ (pow_nonneg hq D) (pow_le_pow_left₀ hq hb D) 2).trans
    rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
    have h := mul_le_mul_of_nonneg_right hd hℓ'.le
    unfold rate at h
    rw [mul_assoc,div_mul_cancel₀ _ hℓ'.ne'] at h
    push_cast; linarith
  have he := exp_bound hℓ hL
  have hp : 64*(N:ℝ)*R ≤ exp (6*log T) := by
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, exp_nat_mul,exp_log hT]
    calc
      _ ≤ T*T^3*T^2 := by gcongr; linarith
      _ = _ := by ring
  have h₁ := hh _ limit_pos.le he.1
  have h₂ := hh _ (mul_nonneg limit_pos.le (sq_nonneg _)) he.2
  have h₃ := mul_le_mul (mul_le_mul hp h₁ (sq_nonneg _) (exp_pos _).le) h₂
    (sq_nonneg _) (by positivity)
  rw [← exp_add,← exp_add] at h₃
  rw [Real.rpow_def_of_pos hT]
  convert h₃ using 1 <;> ring_nf

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset ZeroWindow MeasureTheory Real
namespace ZeroPulse
structure Scales (T B : ℝ) (n D N : ℕ) : Prop where
  hn : 12 ≤ (n:ℝ)
  hr : 4*T*log (log T) ≤ n
  hd : B*rate T ≤ D
  hn' : 8*n*D < N
  hN : 1 < N
  fit : 2+π/(4*T)*N+log T ≤ 100*B*log T
  cost : (16*(4*(N:ℝ)*(limit^D)^2)*(100*B*log T)) * ((limit*(2*log T)^2)^D)^2 ≤ T^(6+432*B)

lemma scales {T B : ℝ} (ht : 104 ≤ T) (hB : 1 ≤ B) (hTB : 100*B ≤ T) :
    ∃ n D N, Scales T B n D N := by
  have hT : 0 < T := by linarith
  have hb : 0 < B := by linarith
  have hℓ := log_log_big (by linarith : 100 ≤ T)
  have hℓ' : 0 < log (log T) := by linarith
  have hL : 1 ≤ log T := by rw [Real.le_log_iff_exp_le hT]; linarith [exp_one_lt_d9]
  have hL' : 0 < log T := by linarith
  have hL'' : log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT]
  have h₁ : 1 ≤ T*log (log T) := one_le_mul_of_one_le_of_one_le (by linarith) hℓ
  have h₂ : 1 ≤ B*rate T := one_le_mul_of_one_le_of_one_le hB (rate_one (by linarith))
  have h₃ : 1 ≤ B*log T := one_le_mul_of_one_le_of_one_le hB hL
  let n := ⌈4*T*log (log T)⌉₊
  let D := ⌈B*rate T⌉₊
  let N := 8*n*D+1
  have hn : 4*T*log (log T) ≤ n := Nat.le_ceil _
  have hd : B*rate T ≤ D := Nat.le_ceil _
  have hn₀ : 12 ≤ (n:ℝ) := by nlinarith
  have hn₁ : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
  have hd₁ : 0 < D := by exact_mod_cast (by linarith : (0:ℝ) < D)
  have hn₂ : (n:ℝ) ≤ 5*T*log (log T) := by
    have h : (n:ℝ) < 4*T*log (log T)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hd₂ : (D:ℝ) ≤ 2*B*rate T := by
    have h : (D:ℝ) < B*rate T + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hN : (N:ℝ) ≤ 81*B*T*log T := by
    unfold N; push_cast
    calc
      _ ≤ 8*(5*T*log (log T))*(2*B*rate T)+1 := by gcongr
      _ = 80*B*T*log T + 1 := by unfold rate; field_simp; ring
      _ ≤ _ := by linarith [one_le_mul_of_one_le_of_one_le (show 1 ≤ T by linarith) h₃]
  have hx : (N:ℝ) ≤ T^3 := by
    apply hN.trans
    calc
      _ ≤ T*T*T := by gcongr; linarith
      _ = _ := by ring
  have hy : 100*B*log T ≤ T^2 := by rw [sq]; gcongr
  refine ⟨n,D,N,hn₀,hn,hd,Nat.lt_succ_self _,?_,?_,cost_ok ht hB hd₂ hx (by positivity) hy⟩
  · exact Nat.succ_lt_succ (by positivity)
  have ht' : π/(4*T)*N ≤ 81*B*log T := by
    calc
      _ ≤ 4/(4*T)*(81*B*T*log T) := by gcongr; linarith [Real.pi_lt_d2]
      _ = _ := by field_simp
  nlinarith

end ZeroPulse
end

noncomputable section
open scoped Classical Real ComplexConjugate
open Polynomial Finset ZeroWindow MeasureTheory Real
namespace ZeroPulse

theorem produce {T B A : ℝ} {Z : Finset ℝ} (ht : 104 ≤ T) (hB : 1 ≤ B)
    (hTB : 100*B ≤ T) (hz : Thin Z T B) (hZ : Data Z A T) (ha : AtomsReady Z (log T))
    (g : ℝ) (hg : g ∈ Z) (hg' : T/2 ≤ g) :
    ∃ f, (win f (600*B*log T) ∧ 0 < mu g ∧ ∀ y, hit y → y ≤ T → y ≠ g → kill f y) ∧
      gap Z T g / T^(6+432*B) ≤ ‖J f g 0‖ := by
  have hT : 0 < T := by linarith
  have hL := Real.log_pos (by linarith : 1 < T)
  have hb : 0 < B := by linarith
  obtain ⟨n,D,N,hc⟩ := scales ht hB hTB
  obtain ⟨P,hp,hq,hk,hr⟩ := both_sides ht hz hZ hg hg' hc.hn hc.hr hc.hd
  have hd := hp.trans_lt hc.hn'
  let δ := π/(4*T)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hF := ((pulse_local P N δ g hδ).real (orient (P.eval 1))).even
  have hR : 0 < 100*B*log T := by positivity
  have hM : 0 < 4*(N:ℝ)*(limit^D)^2 := by
    have hn : 0 < N := lt_trans zero_lt_one hc.hN
    have := limit_pos
    positivity
  have he : sym (signal P N δ g) := by
    intro x; simp [signal,addFlip,add_comm]
  obtain ⟨W,hw⟩ := blanket ha (by nlinarith) hR
  obtain ⟨f,hf,hy,hj⟩ := normalize hw hR hM hc.fit hL.le
    (show 6*(100*B*log T) ≤ 600*B*log T by linarith) hF he
    (signal_bound (sq_nonneg _) hq N δ g) hg (hZ.mult g hg)
    (fun _ hy => signal_kill hd hc.hN hδ hr hy)
  refine ⟨f,⟨hf,hZ.mult g hg,?_⟩,?_⟩
  · intro y h₁ h₂ h₃
    have h₄ := (hZ.spec y).mpr ⟨h₁,h₂⟩
    exact ⟨hZ.mult _ h₄,hy y (mem_erase.mpr ⟨h₃,h₄⟩)⟩
  rw [div_le_iff₀ (by positivity)]
  have he' := (signal_peak hd hc.hN hδ hr hg (hZ.mult g hg)).trans hj
  apply hk.trans
  apply (mul_le_mul_of_nonneg_right he' (sq_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hc.cost (norm_nonneg _)


end ZeroPulse
end
theorem Conjectures.TriangleLogSaving.Zc01 : (open MeasureTheory in
open scoped Classical in
RiemannHypothesis →
let rho := fun y : ℝ => (1/2:ℂ)+Complex.I*(y:ℂ)
let mu := fun y => analyticOrderNatAt riemannZeta (rho y)
let hit := fun y : ℝ => 0 < y ∧ riemannZeta (rho y) = 0
let J := fun (f : ℝ → ℝ) (y : ℝ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp (Complex.I*(y*x:ℝ)) * f x
let kill := fun f y => 0 < mu y ∧ ∀ j : ℕ, j < mu y → J f y j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1
let win := fun (f : ℝ → ℝ) (w : ℝ) =>
  (∀ l : ℕ, ContDiff ℝ l f) ∧ sym f ∧ prob f ∧ ∀ x, w < 2*|x| → f x = 0
let full := fun (T : ℝ) (Z : Finset ℝ) =>
  ∀ y, y ∈ Z ↔ hit y ∧ y ≤ T
let pulse := fun (T w g : ℝ) (f : ℝ → ℝ) =>
 win f w ∧ 0 < mu g ∧ ∀ y, hit y → y ≤ T → y ≠ g → kill f y
∃ C A T₀ : ℝ, 0 < C ∧ 0 < A ∧ 2 ≤ T₀ ∧
 ∀ T : ℝ, T₀ ≤ T → ∃ Z : Finset ℝ, full T Z ∧
 ∀ g ∈ Z, T/2 ≤ g →
  let P := ∏ y ∈ Z.erase g, (min 1 (|g-y| * Real.log T))^(mu y)
  ∃ f, pulse T (C*Real.log T) g f ∧ P / T^A ≤ ‖J f g 0‖) := by
  intro h
  obtain ⟨B,hB,hthin⟩ := ZeroPulse.thin h
  obtain ⟨A,T₀,hA⟩ := ZeroPulse.supply h
  refine ⟨600*B,6+432*B,max T₀ (max 104 (100*B)),by linarith,by linarith,
    by exact le_trans (by norm_num : (2:ℝ) ≤ 104) ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro T hT
  rw [max_le_iff,max_le_iff] at hT
  obtain ⟨ht,h₁,h₂⟩ := hT
  obtain ⟨Z,hz,ha⟩ := hA T ht
  exact ⟨Z,hz.spec,ZeroPulse.produce h₁ hB h₂ (hthin h₁ hz) hz ha⟩
