import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

-- ArcChar
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Arc

open scoped ComplexConjugate

variable {P : ℕ} [Fact P.Prime]

theorem norm_sq_as_mul (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem char_conj (x : ZMod P) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  rfl

theorem sum_wave (t : ZMod P) :
    ∑ i : ZMod P, ZMod.stdAddChar (t * i) = if t = 0 then (P : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar P h)

private theorem char_angle (t : ℤ) :
    ZMod.stdAddChar (t : ZMod P) =
    Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) / P : ℝ) : ℂ)) := by
  rw [ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

theorem chord_upper (t : ℤ) :
    ‖ZMod.stdAddChar (t : ZMod P) - 1‖ ≤ 8 * |(t : ℝ)| / P := by
  rw [char_angle]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg
    (show (0 : ℝ) ≤ 2*Real.pi by positivity),
    abs_of_nonneg (Nat.cast_nonneg P : (0 : ℝ) ≤ P)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)) (by positivity)

theorem chord_lower (t : ℤ) (ht : |t| * 2 ≤ (P : ℤ)) :
    4 * |(t : ℝ)| / P ≤ ‖ZMod.stdAddChar (t : ZMod P) - 1‖ := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hp' := Real.pi_pos
  have ht' : |(t : ℝ)| * 2 ≤ (P : ℝ) := by exact_mod_cast ht
  have hs : |Real.pi * (t : ℝ) / P| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hp', div_le_div_iff₀ hp (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left ht' hp'.le]
  rw [char_angle, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * (t : ℝ) / P / 2 = Real.pi * (t : ℝ) / P by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hs)
    (show (0 : ℝ) ≤ 2 by norm_num))
  rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hp']
  exact le_of_eq (by field_simp; ring)

def wave (i : ZMod P) (b : ℕ) : ℂ :=
  ZMod.stdAddChar ((b : ZMod P)*i)

theorem wave_unit (i : ZMod P) (b : ℕ) : ‖wave i b‖ = 1 := by
  simp [wave, ZMod.stdAddChar_apply]


def Major (B : ℕ) (i : ZMod P) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ B ∧ ∃ t : ℤ, |t| ≤ (B:ℤ) ∧ (t : ZMod P) = (k : ZMod P)*i

def Close (X R : ℕ) (i : ZMod P) (d : ℕ) : Prop :=
  ∃ t : ℤ, |t| ≤ (X:ℤ)*R ∧ (t : ZMod P) = (d : ZMod P)*i

theorem wave_pow (i : ZMod P) (d j : ℕ) : wave i (j*d) = wave i d ^ j := by
  rw [wave,wave, ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,Nat.cast_mul,mul_assoc]

theorem wave_mul (i : ZMod P) (d j : ℕ) : wave i (d+j) = wave i d * wave i j := by
  rw [wave,wave,wave, Nat.cast_add,add_mul,AddChar.map_add_eq_mul]

theorem geom {X R : ℕ} (hX : 0 < X) (hp' : P ≤ 64*X^3)
    (i : ZMod P) (d L : ℕ) (hf : ¬ Close X R i d) :
    ‖∑ j ∈ range L, wave i (j*d)‖ * R ≤ 64*(X:ℝ)^2 := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  let t := ((d : ZMod P) * i).valMinAbs
  have hl : 4 * |(t : ℝ)| / P ≤ ‖wave i d - 1‖ := by
    have hs : |t| * 2 ≤ (P : ℤ) := by
      rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_le]
      exact ⟨(ZMod.valMinAbs_mem_Ioc _).1.le, (ZMod.valMinAbs_mem_Ioc _).2⟩
    have hh := chord_lower (P := P) t hs
    simpa [t, wave] using hh
  have hf' : (X:ℝ)*R ≤ |(t:ℝ)| := by
    have hh : (X:ℤ)*R ≤ |t| := le_of_not_gt (fun h => hf ⟨t,h.le,by simp [t]⟩)
    exact_mod_cast hh
  have hu : ‖∑ j ∈ range L, wave i (j*d)‖ * ‖wave i d - 1‖ ≤ 2 := by
    simp_rw [wave_pow]
    rw [← norm_mul,geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,wave_unit,one_pow,norm_one]
    norm_num
  have hk := (mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans hu
  rw [← mul_div_assoc, div_le_iff₀ hp] at hk
  have hh : (P:ℝ) ≤ 64*(X:ℝ)^3 := by exact_mod_cast hp'
  apply (mul_le_mul_iff_of_pos_right (show (0:ℝ) < X by positivity)).mp
  have hu' := mul_le_mul_of_nonneg_left hf' (norm_nonneg (∑ j ∈ range L, wave i (j*d)))
  linarith

end HD03.Arc
end
end

-- ArcEnergy
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Arc

open scoped ComplexConjugate

variable {P : ℕ} [Fact P.Prime]

variable {α : Type} {S : Finset α} {b : α → ℕ} {w : α → ℝ} {X L : ℕ}

def amp (S : Finset α) (b : α → ℕ) (w : α → ℝ) (i : ZMod P) :=
  ∑ x ∈ S, (w x:ℂ)*wave i (b x)

theorem amp_bound (h : ∀ x ∈ S, |w x| ≤ 1) (i : ZMod P) :
    ‖amp S b w i‖ ≤ (S.card:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ S, (1:ℝ) := sum_le_sum fun x hx => by
      rw [norm_mul, wave_unit, mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact h x hx
    _ = _ := by simp

theorem amp_expand (S : Finset α) (b : α → ℕ) (w : α → ℝ) (i : ZMod P) :
    ((‖amp S b w i‖^2 : ℝ):ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, ((w x:ℂ)*w y)*
        ZMod.stdAddChar (((b x:ZMod P) - (b y:ZMod P))*i) := by
  rw [norm_sq_as_mul,amp,map_sum,sum_mul]
  refine sum_congr rfl (fun x _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  rw [map_mul,Complex.conj_ofReal,wave,wave,char_conj,mul_mul_mul_comm,
    ← AddChar.map_add_eq_mul,sub_mul,sub_eq_add_neg]

theorem parseval (S : Finset α) (b : α → ℕ) (w : α → ℝ)
    (hi : Set.InjOn b ↑S) (hu : ∀ x ∈ S, b x < P) :
    ∑ i : ZMod P, ‖amp S b w i‖^2 = (P:ℝ)* ∑ x ∈ S, w x^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
  simp_rw [amp_expand]
  rw [sum_comm]
  refine sum_congr rfl (fun x hx => ?_)
  rw [sum_comm]
  simp_rw [← mul_sum,sum_wave,sub_eq_zero]
  rw [sum_eq_single_of_mem x hx]
  · simp; ring
  intro y hy hn
  have he : (b x:ZMod P) ≠ (b y:ZMod P) := by
    intro heq
    have h := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hu x hx), ZMod.val_natCast_of_lt (hu y hy)] at h
    exact hn (hi hy hx h.symm)
  simp [he]

def kern (i : ZMod P) (L d : ℕ) := ‖∑ p ∈ range L, wave i (p*d)‖

theorem kern_le (i : ZMod P) (L d : ℕ) : kern i L d ≤ L := by
  refine (norm_sum_le _ _).trans ?_
  simp [wave_unit]

theorem kern_diff (i : ZMod P) (L a b : ℕ) :
    ‖∑ p ∈ range L, ZMod.stdAddChar ((((p*a:ℕ):ZMod P) - ((p*b:ℕ):ZMod P))*i)‖ =
      kern i L (Nat.dist a b) := by
  rcases le_total b a with h|h
  · rw [Nat.dist_eq_sub_of_le_right h]
    unfold kern wave
    apply congrArg norm
    refine sum_congr rfl (fun p _ => ?_)
    rw [Nat.mul_sub,Nat.cast_sub (Nat.mul_le_mul_left _ h)]
  · rw [Nat.dist_eq_sub_of_le h]
    unfold kern
    rw [← RCLike.norm_conj (∑ p ∈ range L, wave i (p*(b-a))),map_sum]
    apply congrArg norm
    refine sum_congr rfl (fun p _ => ?_)
    rw [wave,char_conj,Nat.mul_sub,Nat.cast_sub (Nat.mul_le_mul_left _ h), ← neg_mul,neg_sub]

theorem local_square (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ a ∈ S, |w a| ≤ 1)
    (i : ZMod P) (L : ℕ) :
    (∑ p ∈ range L, ‖amp S (p*·) w i‖^2) ≤
      ∑ z ∈ S ×ˢ S, kern i L (Nat.dist z.1 z.2) := by
  have h : 0 ≤ ∑ p ∈ range L, ‖amp S (p*·) w i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg h, ← Complex.norm_real,Complex.ofReal_sum]
  simp_rw [amp_expand]
  rw [sum_comm,sum_product]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_)
  rw [sum_comm]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
  rw [← mul_sum,norm_mul,kern_diff]
  apply mul_le_of_le_one_left (norm_nonneg _)
  simp only [norm_mul, Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hw b hb)).trans (hw a ha)

end HD03.Arc
end
end

-- ArcCS
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Arc

variable {ι ν : Type} {I : Finset ι} {V : Finset ν}
    {F G : ι → ν → ℂ} {L : ι → ℂ} {h : ν → ℝ} {C D H A : ℝ}

theorem off_bound (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hh : ∀ j ∈ V, 0 < h j) (hH : ∑ j ∈ V, (h j)⁻¹ ≤ H)
    (hf : ∀ i ∈ I, ∑ j ∈ V, h j * ‖F i j‖^2 ≤ D)
    (hg : ∀ j ∈ V, ∑ i ∈ I, ‖G i j‖^2 ≤ A) (hl : ∑ i ∈ I, ‖L i‖^2 ≤ A) :
    (∑ i ∈ I, ∑ j ∈ V, ‖F i j * L i * G i j‖)^2 ≤ A^2 * (D*H) := by
  let r (z : ι × ν) := ‖F z.1 z.2 * L z.1 * G z.1 z.2‖
  let f (z : ι × ν) := ‖L z.1‖^2*(h z.2*‖F z.1 z.2‖^2)
  let g (z : ι × ν) := (h z.2)⁻¹*‖G z.1 z.2‖^2
  have h1 (z) (hz : z ∈ I ×ˢ V) : 0 ≤ f z :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (hh z.2 (mem_product.mp hz).2).le (sq_nonneg _))
  have h2 (z) (hz : z ∈ I ×ˢ V) : 0 ≤ g z :=
    mul_nonneg (inv_nonneg.mpr (hh z.2 (mem_product.mp hz).2).le) (sq_nonneg _)
  have h3 (z) (hz : z ∈ I ×ˢ V) : (r z)^2 ≤ f z * g z := by
    have hn := (hh z.2 (mem_product.mp hz).2).ne'
    simp only [r,f,g,norm_mul]
    apply le_of_eq
    field_simp
  have hm := sum_sq_le_sum_mul_sum_of_sq_le_mul (I ×ˢ V) h1 h2 h3
  rw [sum_product] at hm
  have hu : ∑ z ∈ I ×ˢ V, f z ≤ A*D := by
    rw [sum_product]
    simp only [f,← mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl hD)
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (sq_nonneg _)
  have hv : ∑ z ∈ I ×ˢ V, g z ≤ H*A := by
    rw [sum_product,sum_comm]
    simp only [g,← mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hH hA)
    rw [sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hg j hj)
      (inv_nonneg.mpr (hh j hj).le)
  refine hm.trans ((mul_le_mul hu hv (sum_nonneg h2) (mul_nonneg hA hD)).trans_eq ?_)
  ring

theorem on_bound (hA : 0 ≤ A)
    (hf : ∀ i ∈ I, ∑ j ∈ V, ‖F i j‖ ≤ A)
    (hg : ∀ i ∈ I, ∀ j ∈ V, ‖G i j‖ ≤ A) (hl : ∀ i ∈ I, ‖L i‖ ≤ C) :
    (∑ i ∈ I, ∑ j ∈ V, ‖F i j * L i * G i j‖) ≤ I.card*(A*C*A) := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hf i hi) ((norm_nonneg _).trans (hl i hi))) hA
  rw [sum_mul,sum_mul] at hu
  refine le_trans (sum_le_sum ?_) hu
  intro j hj
  rw [norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hl i hi) (norm_nonneg _)) (hg i hi j hj)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hl i hi)))

end HD03.Arc
end
end

-- ArcTri
section
open Finset
open scoped Classical
noncomputable section
namespace HD03.Arc

open scoped ComplexConjugate

variable {P : ℕ} [Fact P.Prime]

variable {α β ν : Type} {S : Finset α} {U : Finset β} {T : Finset ℕ} {V : Finset ν}
    {b : α → ℕ} {d : β → ℕ} {w : α → ℝ} {g : β → ℝ} {k : α → ν}

theorem triple_char (a b n : ℕ) (ha : a+b < P) (hn : n < P) :
    (∑ i : ZMod P, wave i a * wave i b * wave (-i) n) =
      if a+b = n then (P:ℂ) else 0 := by
  have he (i : ZMod P) : wave i a * wave i b * wave (-i) n =
      ZMod.stdAddChar ((((a+b : ℕ):ZMod P) - (n:ZMod P))*i) := by
    rw [← wave_mul,wave,wave,← AddChar.map_add_eq_mul,sub_mul,mul_neg,sub_eq_add_neg]
  have hi : (((a+b : ℕ):ZMod P) = (n:ZMod P)) ↔ a+b = n := by
    constructor
    · intro h
      have h' := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hn] at h'
    · intro h; rw [h]
  simp_rw [he,sum_wave,sub_eq_zero,hi]

def tri (S : Finset α) (U : Finset β) (T : Finset ℕ)
    (b : α → ℕ) (d : β → ℕ) (w : α → ℝ) (g : β → ℝ) (v : ℕ → ℝ) :=
  ∑ x ∈ S, ∑ y ∈ U, ∑ n ∈ T, if b x + d y = n then w x * g y * v n else 0

theorem tri_sum (hb : ∀ x ∈ S, ∀ y ∈ U, b x+d y < P) (ht : ∀ n ∈ T, n < P)
    (w : α → ℝ) (g : β → ℝ) (v : ℕ → ℝ) :
    (∑ i : ZMod P, amp S b w i * amp U d g i * amp T id v (-i)) =
    (P:ℂ)*(tri S U T b d w g v:ℂ) := by
  unfold tri
  simp only [Complex.ofReal_sum, mul_sum]
  unfold amp
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp_rw [mul_sum U,sum_mul U]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have h (i : ZMod P) :
      (w x:ℂ)*wave i (b x)*((g y:ℂ)*wave i (d y))*((v n:ℂ)*wave (-i) n) =
      ((w x:ℂ)*g y*v n)*(wave i (b x)*wave i (d y)*wave (-i) n) := by ring
  simp only [id_eq,h,← mul_sum,triple_char _ _ _ (hb x hx y hy) (ht n hn)]
  split <;> simp
  ring

def fibre (S : Finset α) (k : α → ν) (j : ν) := S.filter fun a => k a = j

def trilinear (S : Finset α) (U : Finset β) (T : Finset ℕ)
    (b : α → ℕ) (d : β → ℕ) (w : α → ℝ) (g : β → ℝ) (k : α → ν) (v : ℕ → ν → ℝ) :=
  ∑ n ∈ T, ∑ z ∈ (S ×ˢ U).filter (fun z => b z.1 + d z.2 = n),
    w z.1 * g z.2 * v n (k z.1)

theorem transfer (hb : ∀ x ∈ S, ∀ y ∈ U, b x+d y < P) (ht : ∀ n ∈ T, n < P)
    (hk : ∀ x ∈ S, k x ∈ V) (w : α → ℝ) (g : β → ℝ) (v : ℕ → ν → ℝ) :
    (∑ i : ZMod P, ∑ j ∈ V, amp (fibre S k j) b w i * amp U d g i *
      amp T id (fun n => v n j) (-i)) = (P:ℂ)*(trilinear S U T b d w g k v:ℂ) := by
  have t (j) : ∀ x ∈ fibre S k j, ∀ y ∈ U, b x + d y < P :=
    fun x hx => hb x (mem_filter.mp hx).1
  rw [sum_comm]
  simp_rw [fun j => tri_sum (t j) ht w g (fun n => v n j)]
  rw [← mul_sum,← Complex.ofReal_sum]
  congr 2
  unfold trilinear
  simp_rw [sum_filter,sum_product]
  rw [sum_comm]
  have hm : (S : Set α).MapsTo k ↑V := hk
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro j _
  unfold tri fibre
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm,(mem_filter.mp hx).2]

end HD03.Arc
end
end
