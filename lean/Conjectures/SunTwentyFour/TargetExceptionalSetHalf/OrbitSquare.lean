import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.OrbitMass

-- The centered pair convention follows allezgavin's Sun24ExceptionalSet11Part16.
open Finset S24
open scoped Classical
noncomputable section
namespace HalfSun.OrbitEst

variable {q L Y : ℕ} [NeZero q] {D : ℝ}

def pair (q L Y a b : ℕ) [NeZero q] (x y : ZMod q) : ℝ :=
  if x = 0 ∧ y = 0 then 0 else F q L Y a x * F q L Y b y

def row (q L Y a b : ℕ) [NeZero q] (i l : ZMod q) : ℝ :=
  ∑ c : (ZMod q)ˣ, pair q L Y a b i ((↑c⁻¹:ZMod q)*l) *
    pair q L Y a b ((c:ZMod q)*i) l

private theorem expand_one (v : (ZMod q)ˣ → ℝ) :
    (∑ r, v r)^2 = ∑ r, ∑ c, v r * v (c*r) := by
  rw [sq,sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact (Fintype.sum_equiv (Equiv.mulRight r) _ _ (fun _ => rfl)).symm

private theorem rotate (P : ZMod q → ZMod q → ℝ) (r c : (ZMod q)ˣ) :
    (∑ h : XVPair q, P ((r:ZMod q)*h.1) ((r:ZMod q)*h.2) *
      P (((c*r : (ZMod q)ˣ):ZMod q)*h.1) (((c*r : (ZMod q)ˣ):ZMod q)*h.2)) =
    ∑ h : XVPair q, P h.1 ((↑c⁻¹:ZMod q)*h.2) * P ((c:ZMod q)*h.1) h.2 := by
  refine Fintype.sum_equiv (Equiv.prodCongr r.mulLeft (c*r).mulLeft) _ _ ?_
  rintro ⟨x,y⟩
  simp [Units.mulLeft_apply,mul_assoc]

theorem square (q L Y a b : ℕ) [NeZero q] :
    (∑ h : XVPair q, (∑ c : (ZMod q)ˣ,
      ‖xvPairCoeff q (seg L a Y) (seg L b Y) ((c:ZMod q)*h.1,(c:ZMod q)*h.2)‖)^2) =
      (Fintype.card ((ZMod q)ˣ) : ℝ) * ∑ i, ∑ l, row q L Y a b i l := by
  have hp (x y : ZMod q) :
      ‖xvPairCoeff q (seg L a Y) (seg L b Y) (x,y)‖ = pair q L Y a b x y := by
    simp only [xvPairCoeff,Prod.mk.injEq, pair, F]
    split <;> simp
  simp_rw [hp,expand_one]
  rw [sum_comm]
  apply Eq.trans (b := ∑ _r : (ZMod q)ˣ, ∑ i, ∑ l, row q L Y a b i l)
  · refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    simp_rw [rotate (pair q L Y a b) r]
    rw [sum_comm,Fintype.sum_prod_type]
    rfl
  · rw [sum_const, card_univ,nsmul_eq_mul]

private theorem row_swap (L Y a b : ℕ) (i l : ZMod q) :
    row q L Y a b i l = row q L Y b a l i := by
  have hp (x y : ZMod q) : pair q L Y a b x y = pair q L Y b a y x := by
    simp only [pair,and_comm,mul_comm]
  unfold row
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun c => ?_
  change _ = pair q L Y b a l ((↑(c⁻¹)⁻¹:ZMod q)*i) * pair q L Y b a ((↑c⁻¹:ZMod q)*l) i
  rw [inv_inv,hp,hp,mul_comm]

private theorem row_eq (L Y a b : ℕ) (i l : ZMod q) (hi : i ≠ 0) :
    row q L Y a b i l = (F q L Y a i * F q L Y b l) *
      ∑ c : (ZMod q)ˣ, F q L Y a ((c:ZMod q)*i) * F q L Y b ((↑c⁻¹:ZMod q)*l) := by
  rw [row,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [pair,hi,nz_mul hi c,false_and,ite_false]
  ring

private theorem axis_rows (H : Budget q D) (hY : 1 ≤ Y) (hL : 1 ≤ L)
    (hc : q.Coprime L) (a b : ℕ) :
    (∑ i ∈ nz q, row q L Y a b i 0) ≤ 4*D^3*(cap q Y)^2 := by
  have hd : 0 ≤ D := le_trans zero_le_one H.one
  calc
    _ ≤ (∑ i ∈ nz q, F q L Y a i * mult i) * (2*D*(cap q Y)^2) := by
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      have hh : i ≠ 0 := (mem_filter.mp hi).2
      rw [row_eq L Y a b i 0 hh]
      simp only [mul_zero,←sum_mul]
      calc
        _ ≤ (F q L Y a i * cap q Y) * (mult i * (2*D) * cap q Y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (cap_le hY hL _) (positiveF ..))
            (mul_le_mul (axis H hL hc Y a i hh) (cap_le hY hL _) (positiveF ..)
              (mul_nonneg (positiveMult i) (by positivity)))
            (mul_nonneg (sum_nonneg fun _ _ => positiveF ..) (positiveF ..))
            (mul_nonneg (positiveF ..) (positiveCap ..))
        _ = _ := by ring
    _ ≤ 2*D^2*(2*D*(cap q Y)^2) :=
      mul_le_mul_of_nonneg_right (weighted H hL hc Y a) (by positivity)
    _ = _ := by ring

private theorem cross_rows (H : Budget q D) (hY : 1 ≤ Y) (hL : 1 ≤ L)
    (hc : q.Coprime L) (hs : q ≤ Y^2) (a b : ℕ) :
    (∑ i ∈ nz q, ∑ l ∈ nz q, row q L Y a b i l) ≤ 32*D^5*(cap q Y)^2 := by
  calc
    _ ≤ (∑ i ∈ nz q, F q L Y a i * mult i) * (∑ l ∈ nz q, F q L Y b l) *
        (8*D^2*(cap q Y)^2) := by
      rw [sum_mul_sum,sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [sum_mul]
      refine sum_le_sum fun l hl => ?_
      have hh : i ≠ 0 := (mem_filter.mp hi).2
      have hh' : l ≠ 0 := (mem_filter.mp hl).2
      rw [row_eq L Y a b i l hh]
      exact (mul_le_mul_of_nonneg_left (cross H hY hL hc hs a b hh hh')
        (mul_nonneg (positiveF ..) (positiveF ..))).trans_eq (by ring)
    _ ≤ (2*D^2)*(2*D)*(8*D^2*(cap q Y)^2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (weighted H hL hc Y a) (plain H hL hc Y b)
          (sum_nonneg fun _ _ => positiveF ..) (by positivity)) (by positivity)
    _ = _ := by ring

private theorem split_sum (f : ZMod q → ℝ) : ∑ i, f i = f 0 + ∑ i ∈ nz q, f i := by
  rw [show nz q = univ.erase (0:ZMod q) by ext; simp [nz]]
  exact (add_sum_erase _ f (mem_univ _)).symm

theorem all_rows (H : Budget q D) (hY : 1 ≤ Y) (hL : 1 ≤ L)
    (hc : q.Coprime L) (hs : q ≤ Y^2) (a b : ℕ) :
    (∑ i, ∑ l, row q L Y a b i l) ≤ 40*D^5*(cap q Y)^2 := by
  have hz : row q L Y a b 0 0 = 0 := by simp [row,pair]
  have he : (∑ l ∈ nz q, row q L Y a b 0 l) = ∑ l ∈ nz q, row q L Y b a l 0 :=
    sum_congr rfl fun l _ => row_swap ..
  rw [split_sum,split_sum (row q L Y a b 0),hz,zero_add,he]
  simp_rw [split_sum (row q L Y a b _)]
  rw [sum_add_distrib]
  refine (add_le_add (axis_rows H hY hL hc b a) (add_le_add
    (axis_rows H hY hL hc a b) (cross_rows H hY hL hc hs a b))).trans ?_
  have hh : D^3 ≤ D^5 := pow_le_pow_right₀ H.one (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (cap q Y))]

end HalfSun.OrbitEst
