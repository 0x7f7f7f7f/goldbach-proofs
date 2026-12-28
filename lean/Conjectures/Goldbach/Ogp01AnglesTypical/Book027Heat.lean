import Conjectures.Goldbach.Ogp01AnglesTypical.Book008PrimeMass
import Conjectures.Goldbach.Ogp01AnglesTypical.Book011Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book017Hecke
import Conjectures.Goldbach.Ogp01AnglesTypical.Book025Delta
import Conjectures.Goldbach.Ogp01AnglesTypical.Book026Climb
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Heat.Shift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
variable [NeZero Q]
def reduce (h : r ∣ Q) : ZMod Q →+* ZMod r := ZMod.castHom h _
def raised (Q : ℕ) (u : ZMod r) : ZMod Q := ((Q/r:ℕ):ZMod Q)*(u.val:ZMod Q)
variable [NeZero r]
lemma raised_phase (h : r ∣ Q) (u : ZMod r) (x : ZMod Q) :
    stdAddChar (raised Q u * x) = stdAddChar (u * reduce h x) := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  have ht := ZMod.stdAddChar_coe (N:=Q) (((Q/r:ℕ):ℤ)*u.val*i)
  have ht' := ZMod.stdAddChar_coe (N:=r) ((u.val:ℤ)*i)
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at ht
  rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at ht'
  rw [raised,ht,map_intCast,ht']
  simp only [Int.cast_mul,Int.cast_natCast]
  congr 1
  have hp : (Q:ℂ) ≠ 0 := Zag.q_ne
  have hr : (r:ℂ) ≠ 0 := Zag.q_ne
  have hh : (r:ℂ)*((Q/r:ℕ):ℂ) = Q := by exact_mod_cast Nat.mul_div_cancel' h
  field_simp
  linear_combination (u.val:ℂ)*i * hh
omit [NeZero r] in
lemma raised_nil (h : r^2 ∣ Q) (u : ZMod r) : raised Q u ^ 2 = 0 := by
  have h₁ : r ∣ Q := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans h
  have h₂ : r ∣ Q/r := by
    have hr : 0 < r := Nat.pos_of_dvd_of_pos h₁ (NeZero.pos Q)
    rw [← Nat.mul_dvd_mul_iff_left hr,Nat.mul_div_cancel' h₁,← sq]
    exact h
  rw [raised,mul_pow,← Nat.cast_pow]
  have he : (((Q/r)^2:ℕ):ZMod Q) = 0 := by
    rw [ZMod.natCast_eq_zero_iff,sq]
    exact (Nat.mul_div_cancel' h₁).symm.dvd.trans (Nat.mul_dvd_mul_right h₂ (Q/r))
  rw [he,zero_mul]
omit [NeZero r] in
lemma raised_nat (h : r ∣ Q) (u : ZMod r) (n : ℕ) [NeZero r] :
    stdAddChar (raised Q u * (n:ZMod Q)) = stdAddChar (u * (n:ZMod r)) := by
  rw [raised_phase h,map_natCast]
omit [NeZero Q] [NeZero r] in
lemma inverse_shift (d : (ZMod Q)ˣ) (c : ZMod Q) (hc : c^2 = 0) :
    (-(d⁻¹).val+c) * (-d.val-c*d.val^2) = 1 := by
  have h : (d⁻¹).val*d.val = 1 := d.inv_mul
  linear_combination (1+c*d.val)*h - d.val^2*hc
omit [NeZero Q] [NeZero r] in
lemma reduce_reduce (h : r ∣ Q) (h' : q ∣ r) (x : ZMod Q) :
    reduce h' (reduce h x) = reduce (h'.trans h) x := by
  obtain ⟨i,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast,map_intCast,map_intCast]
end GLPrime.Eisen.Heat
end
end

-- Heat.Reverse
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
variable [NeZero Q]
def atRes (k : ℕ) (f : ℕ → ℂ) (X : ℝ) (a : ZMod Q) :=
  read k f X (a.val/Q)
lemma opposite (b : ZMod Q) (n : ℕ) :
    phase (-b.val/Q) n = stdAddChar (-b*(n:ZMod Q)) := by
  have ht := ZMod.stdAddChar_coe (N:=Q) ((-(b.val:ℤ))*n)
  rw [Int.cast_mul,Int.cast_neg,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
  rw [phase,ht]
  push_cast
  congr 1
  ring
lemma modular_sum (hf : Form N k ξ f) (h : N ∣ Q) {a b : ZMod Q}
    (hab : a*b = 1) (hX : 0 < X) :
    HasSum (fun n => Complex.I ^ k * ξ (reduce h b) *
      (mode k f (length Q X) n * stdAddChar (-b*(n:ZMod Q)))) (atRes k f X a) := by
  obtain ⟨v,hv⟩ := lift_residue hab
  have he := read_modular hf h _ v _ hv hX
  rw [Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at he
  have hh : (b.val:ZMod N) = reduce h b := by
    rw [← map_natCast (reduce h),ZMod.natCast_zmod_val]
  rw [hh] at he
  rw [atRes,he]
  refine ((mode_sum hf (length_pos Q hX) (-b.val/Q)).mul_left _).congr_fun ?_
  intro n
  rw [opposite]
variable [NeZero q] [NeZero r]
variable (hr : r ∣ Q) (hN : N ∣ r) (hq : q ∣ r) (j₀ : ZMod q)
def correction (ξ : DirichletCharacter ℂ N) (c : ZMod r) (m : ℕ) (d : ZMod r) :=
  ξ (reduce hN (-d-c*d^2)) * stdAddChar (j₀ * reduce hq (d^2*(m:ZMod r)))
omit [NeZero Q] [NeZero r] in
lemma correction_le (ξ : DirichletCharacter ℂ N) (c : ZMod r) (m : ℕ) (d : ZMod r) :
    ‖correction hN hq j₀ ξ c m d‖ ≤ 1 := by
  rw [correction,norm_mul,Delta.norm_e,mul_one]
  exact ξ.norm_le_one _
def center (d : (ZMod Q)ˣ) := -(d⁻¹).val + raised Q j₀
omit [NeZero r] in
lemma correction_eq (ξ : DirichletCharacter ℂ N) (m : ℕ) (d : ZMod Q) :
    ξ (reduce (hN.trans hr) (-d-raised Q j₀*d^2)) *
      stdAddChar (-(-d-raised Q j₀*d^2)*(m:ZMod Q)) =
    correction hN hq j₀ ξ (reduce hr (raised Q j₀)) m (reduce hr d) *
      stdAddChar (d*(m:ZMod Q)) := by
  have he : -(-d-raised Q j₀*d^2)*(m:ZMod Q) =
      raised Q j₀*(d^2*(m:ZMod Q))+d*(m:ZMod Q) := by ring
  rw [he,AddChar.map_add_eq_mul,raised_phase (hq.trans hr),correction,← mul_assoc,
    ← reduce_reduce hr hN,← reduce_reduce hr hq]
  simp only [map_sub,map_neg,map_mul,map_pow,map_natCast]
omit [NeZero r] in
lemma shifted_modular (hf : Form N k ξ f) (hnq : q^2 ∣ Q) (hX : 0 < X) (d : (ZMod Q)ˣ) :
    HasSum (fun m => (Complex.I ^ k * mode k f (length Q X) m) *
      (correction hN hq j₀ ξ (reduce hr (raised Q j₀)) m (reduce hr d) *
      stdAddChar (d.val*(m:ZMod Q)))) (atRes k f X (center j₀ d)) := by
  refine (modular_sum hf (hN.trans hr) (inverse_shift d _ (raised_nil hnq j₀)) hX).congr_fun ?_
  intro m
  rw [← correction_eq]
  ring
end GLPrime.Eisen.Heat
end
end

-- Heat.Tails
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
lemma geo_bound (hX : 0 < X) :
    (1-Real.exp (-(1/X)))⁻¹ ≤ 1+X := by
  have hp : 0 < 1/X := by positivity
  have hl : Real.exp (-(1/X)) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hp)
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  rw [Real.exp_neg,← one_div,one_sub_div (Real.exp_pos _).ne']
  have hh := Real.add_one_le_exp (1/X)
  have hu : 1+X ≤ X*Real.exp (1/X) := by
    calc
      _ = X*(1/X+1) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hX.le
  field_simp
  linarith
lemma geo_sum (hX : 0 < X) :
    HasSum (fun n : ℕ => Real.exp (-(n/X))) (1-Real.exp (-(1/X)))⁻¹ := by
  have hh := hasSum_geometric_of_lt_one (Real.exp_pos (-(1/X))).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity : 0 < 1/X)))
  refine hh.congr_fun fun i => ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring
lemma truncate (hX : 0 < X) (hR : 0 < R) (hH : X*R ≤ H)
    (hg : HasSum g z) (h₀ : g 0 = 0)
    (hc : ∀ n, ‖g n‖ ≤ R * Real.exp (-(2*n/X))) :
    ‖z - ∑ i ∈ Ioc 0 ⌊H⌋₊, g i‖ ≤ R*(1+X)/Real.exp R := by
  let l (i : ℕ) := if i ∈ Ioc 0 ⌊H⌋₊ then g i else 0
  have hh : HasSum l (∑ i ∈ Ioc 0 ⌊H⌋₊, g i) := by
    have he : HasSum l (∑ i ∈ Ioc 0 ⌊H⌋₊, l i) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by simp only [l,ite_eq_right hi])
    have ht : (∑ i ∈ Ioc 0 ⌊H⌋₊, l i) = ∑ i ∈ Ioc 0 ⌊H⌋₊, g i :=
      sum_congr rfl fun i hi => ite_eq_left hi
    rwa [ht] at he
  rw [← (hg.sub hh).tsum_eq]
  refine (tsum_of_norm_bounded ((geo_sum hX).mul_left (R * Real.exp (-R))) ?_).trans ?_
  swap
  · rw [Real.exp_neg]
    refine (mul_le_mul_of_nonneg_left (geo_bound hX) (by positivity : 0 ≤ R * (Real.exp R)⁻¹)).trans_eq ?_
    ring
  intro i
  change ‖g i - l i‖ ≤ R * Real.exp (-R) * Real.exp (-(i/X))
  by_cases hi : i ∈ Ioc 0 ⌊H⌋₊
  · rw [show l i = g i from ite_eq_left hi,sub_self,norm_zero];positivity
  rw [show l i = 0 from ite_eq_right hi,sub_zero]
  by_cases he : i = 0
  · rw [he,h₀,norm_zero];positivity
  have hu : H < i := by
    apply (Nat.floor_lt ((mul_pos hX hR).le.trans hH)).mp
    exact lt_of_not_ge (fun h => hi (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero he,h⟩))
  have hv := (le_div_iff₀ hX).mpr (show R*X ≤ (i:ℝ) by rw [mul_comm];exact hH.trans hu.le)
  refine (hc _).trans ?_
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [mul_div_assoc];linarith)) hR.le
end GLPrime.Eisen.Heat
end
end

-- Heat.Range
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
structure Range (k : ℕ) (f : ℕ → ℂ) (W R η : ℝ) (j : ℕ) (ε : ℝ) : Prop where
  bounds : Bounded k f R
  data : Data k f η j ε R
  scale : Scale W R η j ε
  far : W^100 ≤ Real.exp R
lemma eventual_far (hδ : 0 < c) :
    ∀ᶠ W : ℝ in atTop, W^100 ≤ Real.exp (W^c) := by
  filter_upwards [(isLittleO_log_rpow_atTop hδ).bound (by norm_num : (0:ℝ) < 1/100),
    eventually_ge_atTop (1:ℝ)] with W he hW
  have hp := zero_lt_one.trans_le hW
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  simp only [Real.norm_of_nonneg (Real.log_nonneg hW),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at he
  push_cast
  linarith
lemma ready (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) :
    ∃ (η : ℝ) (j : ℕ) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧ ∀ᶠ W : ℝ in atTop,
      Range k f W (W^δ) η j ε := by
  obtain ⟨η,j,δ,ε,hδ,hε,h⟩ := Osc.inverse_ready hf hn
  refine ⟨η,j,δ,ε,hδ,hε,?_⟩
  filter_upwards [h,(tendsto_rpow_atTop hδ).eventually (bounded hf),eventual_far hδ]
    with W hs hb hW
  exact ⟨hb,hs.2,hs.1,hW⟩
namespace Range
variable (L : Range k f W R η j ε)
include L
lemma le : R ≤ W := by simpa using L.scale.below (by decide : 1 ≤ 2400)
lemma error {X : ℝ} (hX : 0 < X) (hX' : X ≤ W^4) :
    R*(1+X)/Real.exp R ≤ 1/W^90 := by
  have := L.scale.rp
  have := L.scale.wp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine le_trans ?_ (le_trans L.far (le_of_eq (one_mul _).symm))
  have hW : 2 ≤ W := by linarith [L.le,L.scale.large]
  have he : 1+X ≤ W^5 :=
    calc
      _ ≤ 2*W^4 := by linarith [one_le_pow₀ (n:=4) L.scale.one]
      _ ≤ W*W^4 := by gcongr
      _ = _ := by ring
  exact (mul_le_mul_of_nonneg_right (mul_le_mul L.le he (by positivity) L.scale.wp.le)
    (by positivity : 0 ≤ W^90)).trans
    (by ring_nf;exact pow_le_pow_right₀ L.scale.one (by decide))
end Range
end GLPrime.Eisen.Heat
end
end

-- Heat.Angular
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
variable [NeZero Q]
def wave (g : ℕ → ℂ) (a : ZMod Q) :=
  ∑' n : ℕ, g n * (mask (n:ZMod Q) * stdAddChar (a*(n:ZMod Q)))
lemma wave_bound (a : ZMod Q) (hg : L1 g D) : ‖wave g a‖ ≤ D := by
  have hv (i : ℕ) : ‖mask (i:ZMod Q) * stdAddChar (a*(i:ZMod Q))‖ ≤ 1 := by
    rw [norm_mul,Delta.norm_e,mul_one]
    exact Osc.mask_norm _
  exact (hg.mul hv).total
lemma wave_direct (b : ZMod Q) (hg : L1 g D) :
    (∑ d : (ZMod Q)ˣ, stdAddChar (b*d.val) * wave g (d⁻¹).val) = Delta.direct b g := by
  have hv (d : (ZMod Q)ˣ) : Summable fun n : ℕ =>
      stdAddChar (b*d.val) * (g n * (mask (n:ZMod Q) * stdAddChar ((d⁻¹).val*(n:ZMod Q)))) := by
    apply Summable.mul_left
    apply L1.sum (D:=D)
    refine hg.mul ?_
    intro n
    rw [norm_mul,Delta.norm_e,mul_one]
    exact Osc.mask_norm _
  simp only [wave,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun d _ => hv d),Delta.direct]
  refine tsum_congr fun n => ?_
  rw [Delta.back,mul_sum,mul_sum]
  exact sum_congr rfl (fun _ _ => by ac_rfl)
def mix (F : ZMod r → ℂ) (hr : r ∣ Q) (m : ℕ) (g : ℕ → ℂ) :=
  ∑ d : (ZMod Q)ˣ, F (reduce hr d) * stdAddChar (d.val*(m:ZMod Q)) * wave g (d⁻¹).val
variable [NeZero r]
lemma mix_eq (F : ZMod r → ℂ) (hr : r ∣ Q) (m : ℕ) (hg : L1 g D) :
    mix F hr m g =
      ∑ u : ZMod r, Periodic.hat F u * Delta.direct ((m:ZMod Q)+raised Q u) g := by
  simp_rw [← wave_direct _ hg,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun u : ZMod r => fun d : (ZMod Q)ˣ =>
    Periodic.hat F u * (stdAddChar (((m:ZMod Q)+raised Q u)*d.val)*wave g (d⁻¹).val))]
  refine sum_congr rfl fun d _ => ?_
  rw [← Periodic.invert F (reduce hr d),sum_mul,sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [add_mul,AddChar.map_add_eq_mul,raised_phase hr,mul_comm (reduce hr d)]
  ac_rfl
lemma mix_le (F : ZMod r → ℂ) (hr : r ∣ Q) (m : ℕ) (hg : L1 g D)
    (hF : ∀ u, ‖F u‖ ≤ 1) (hb : ∀ u : ZMod r, ‖Delta.direct ((m:ZMod Q)+raised Q u) g‖ ≤ K) :
    ‖mix F hr m g‖ ≤ (r:ℝ)*K := by
  rw [mix_eq F hr m hg]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ K ?_).trans_eq ?_)
  · intro u _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Periodic.hat_le _ hF _)).trans (hb u)
  rw [card_univ,ZMod.card,nsmul_eq_mul]
end GLPrime.Eisen.Heat
end
end

-- Heat.Mix
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
variable [NeZero Q] (L : Range k f W R η j ε) (U₀ : Band W R r p Q)
include L
lemma Range.mass_le {x : ℝ} (hx : Real.exp x = W^4) (t : ℝ) :
    L1 (base k f x t) (W^2*R^3) := by
  have hu := L.data.base_L1 x t
  refine ⟨hu.zero,fun n => (hu.bound n).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (L.scale.base_power hx) L.scale.rp.le).trans_eq (by ring)
include U₀
omit L in
lemma residue_shift (u : ZMod r) :
    ZMod.castHom U₀.toModulus.aux (ZMod p) ((m:ZMod Q)+raised Q u) = m := by
  have hr := U₀.toModulus.base_pos
  have he : Q/r = p := by rw [U₀.eq,Nat.mul_div_cancel_left p hr]
  rw [raised,map_add,map_natCast,map_mul,map_natCast,he,ZMod.natCast_self,zero_mul,add_zero]
set_option maxRecDepth 10000 in
theorem short_mode (hf : Form N k ξ f) (hN : N ∣ r) (h₂ : N^2 ∣ r)
    {x t : ℝ} (hx : Real.exp x = W^4) (ht : |t| ≤ R)
    (hm : 0 < m) (hm' : (m:ℝ) ≤ R^100) (F : ZMod r → ℂ) (hF : ∀ u, ‖F u‖ ≤ 1) :
    ‖mix F U₀.toModulus.base m (base k f x t)‖ ≤ R*(W^2/R^200) := by
  let _ : NeZero r := ⟨U₀.toModulus.base_pos.ne'⟩
  have := L.scale.wp
  have := L.scale.rp
  have h (u : ZMod r) : ‖Delta.direct ((m:ZMod Q)+raised Q u) (base k f x t)‖ ≤ W^2/R^200 :=
    Osc.inverse_bound U₀ L.scale hf L.data (hN.trans U₀.toModulus.base)
      (h₂.trans U₀.toModulus.base) hx ht hm hm' (residue_shift U₀ u)
  exact (mix_le F U₀.toModulus.base m (L.mass_le hx t) hF h).trans
    (mul_le_mul_of_nonneg_right U₀.width (by positivity))
omit [NeZero Q] in
lemma dual_scale (hX : X = W^4) : length Q X ≤ R^64 := by
  have := L.scale.wp
  rw [length,hX,div_le_iff₀ (by positivity)]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) U₀.q_upper 2).trans_eq (by ring)
omit [NeZero Q] in
lemma dual_cap (hX : X = W^4) : length Q X * R ≤ R^100 := by
  exact (mul_le_mul_of_nonneg_right (dual_scale L U₀ hX) L.scale.rp.le).trans
    (by rw [← pow_succ];exact pow_le_pow_right₀ L.scale.r1 (by decide))
end GLPrime.Eisen.Heat
end
end

-- Heat.Truncate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
variable [NeZero Q] (L : Range k f W R η j ε) (U₀ : Band W R r p Q)
variable [NeZero q] [NeZero r] (hN : N ∣ r) (hq : q ∣ r) (j₀ : ZMod q)
def tint (hr : r ∣ Q) (ξ : DirichletCharacter ℂ N) (m : ℕ) (d : ZMod r) :=
  correction hN hq j₀ ξ (reduce hr (raised Q j₀)) m d
def block (hr : r ∣ Q) (ξ : DirichletCharacter ℂ N)
    (k : ℕ) (f : ℕ → ℂ) (X : ℝ) (d : (ZMod Q)ˣ) (m : ℕ) :=
  (Complex.I ^ k * mode k f (length Q X) m) *
    (tint hN hq j₀ hr ξ m (reduce hr d) * stdAddChar (d.val*(m:ZMod Q)))
def clipped (hr : r ∣ Q) (ξ : DirichletCharacter ℂ N)
    (k : ℕ) (f : ℕ → ℂ) (X R : ℝ) (d : (ZMod Q)ˣ) :=
  ∑ m ∈ Ioc 0 ⌊R^100⌋₊, block hN hq j₀ hr ξ k f X d m
omit [NeZero r] in
lemma block_norm (hr : r ∣ Q) (ξ : DirichletCharacter ℂ N)
    (k : ℕ) (f : ℕ → ℂ) (X : ℝ) (d : (ZMod Q)ˣ) (m : ℕ) :
    ‖block hN hq j₀ hr ξ k f X d m‖ ≤ ‖mode k f (length Q X) m‖ := by
  simp only [block,norm_mul,norm_pow,norm_I,one_pow,one_mul,Delta.norm_e,mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (correction_le _ _ _ _ _ _ _)
include L U₀
omit [NeZero r] in
theorem clip_bound (hf : Form N k ξ f) (hnq : q^2 ∣ r)
    (hX : X = W^4) (d : (ZMod Q)ˣ) :
    ‖atRes k f X (center j₀ d) - clipped hN hq j₀ U₀.toModulus.base ξ k f X R d‖ ≤ 1/W^90 := by
  have := L.scale.wp
  have hx : 0 < X := by rw [hX];positivity
  have hY := length_pos Q hx
  have hy := (dual_scale L U₀ hX).trans
    ((L.scale.below (by decide)).trans (le_self_pow₀ L.scale.one (by decide : (4:ℕ) ≠ 0)))
  let hr := U₀.toModulus.base
  have hs : HasSum (block hN hq j₀ hr ξ k f X d) (atRes k f X (center j₀ d)) :=
    shifted_modular hr hN hq j₀ hf (hnq.trans hr) hx d
  refine (truncate hY L.scale.rp (dual_cap L U₀ hX) hs ?_ (fun n =>
    (block_norm _ _ _ _ _ _ _ _ _ n).trans (L.bounds.mode_le _ hY n))).trans (L.error hY hy)
  rw [block,mode_zero hf,mul_zero,zero_mul]
omit [NeZero r] L U₀ in
theorem clip_wave (hr : r ∣ Q) (ξ : DirichletCharacter ℂ N) (g : ℕ → ℂ)
    (k : ℕ) (f : ℕ → ℂ) (X R : ℝ) :
    (∑ d : (ZMod Q)ˣ, clipped hN hq j₀ hr ξ k f X R d * wave g (d⁻¹).val) =
      ∑ m ∈ Ioc 0 ⌊R^100⌋₊, (Complex.I ^ k * mode k f (length Q X) m) *
        mix (tint hN hq j₀ hr ξ m) hr m g := by
  simp only [clipped,block,mix,sum_mul,mul_sum]
  rw [sum_comm (s:=univ)]
  exact sum_congr rfl (fun m _ => sum_congr rfl (fun d _ => by simp only [mul_assoc]))
end GLPrime.Eisen.Heat
end
end

-- Heat.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {ι κ : Type*} {S : Finset ι} {D : ℝ} {F G : ι → ℂ}
def avg (S : Finset ι) (F : ι → ℂ) := (∑ i ∈ S, F i) / S.card
lemma avg_congr (h : ∀ i ∈ S, F i = G i) : avg S F = avg S G :=
  congrArg (· / (S.card:ℂ)) (sum_congr rfl h)
lemma avg_sub (S : Finset ι) (F G : ι → ℂ) :
    avg S F - avg S G = avg S (fun i => F i - G i) := by rw [avg,avg,avg,sum_sub_distrib,sub_div]
lemma avg_sum (S : Finset ι) (T : Finset κ) (H : ι → κ → ℂ) :
    avg S (fun i => ∑ k ∈ T, H i k) = ∑ k ∈ T, avg S (fun i => H i k) := by
  simp only [avg,← sum_div]
  rw [sum_comm]
lemma avg_mul (S : Finset ι) (z : ℂ) (F : ι → ℂ) :
    avg S (fun i => z * F i) = z * avg S F := by rw [avg,avg,← mul_sum,mul_div_assoc]
lemma avg_const (h : S.Nonempty) (z : ℂ) : avg S (fun _ => z) = z := by
  rw [avg,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast h.card_pos.ne' : (S.card:ℂ) ≠ 0)]
lemma avg_bound (hS : S.Nonempty) (h : ∀ i ∈ S, ‖F i‖ ≤ D) : ‖avg S F‖ ≤ D := by
  rw [avg,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast hS.card_pos)]
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ D h).trans_eq (by rw [nsmul_eq_mul,mul_comm]))
variable [NeZero Q]
def units (Q : ℕ) [NeZero Q] : Finset (ZMod Q)ˣ := univ
lemma units_ne : (units Q).Nonempty := univ_nonempty
lemma units_card : (units Q).card = Q.totient := by rw [units,card_univ,ZMod.card_units_eq_totient]
lemma units_bound {F : (ZMod Q)ˣ → ℂ} (h : ‖∑ i, F i‖ ≤ (Q.totient:ℝ)*D) :
    ‖avg (units Q) F‖ ≤ D := by
  have hh : 0 < (Q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  rw [avg,units_card,norm_div,Complex.norm_natCast,div_le_iff₀ hh,mul_comm]
  exact h
end GLPrime.Eisen.Heat
end
end

-- Heat.Core
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
variable [NeZero Q] (L : Range k f W R η j ε) (U₀ : Band W R r p Q)
variable [NeZero q] [NeZero r] (hN : N ∣ r) (hq : q ∣ r) (j₀ : ZMod q)
def sampled (Q : ℕ) [NeZero Q] (k : ℕ) (f : ℕ → ℂ) (X x t : ℝ) :=
  avg (units Q) fun d => atRes k f X (center j₀ d) * wave (base k f x t) (d⁻¹).val
include L U₀
omit [NeZero r] in
lemma short_piece (hf : Form N k ξ f) (h₂ : N^2 ∣ r) {x t : ℝ}
    (hx : Real.exp x = W^4) (ht : |t| ≤ R) :
    ‖avg (units Q) (fun d => clipped hN hq j₀ U₀.toModulus.base ξ k f (Real.exp x) R d *
      wave (base k f x t) (d⁻¹).val)‖ ≤ 1/R^98 := by
  apply units_bound
  rw [clip_wave]
  have := L.scale.wp
  have := L.scale.rp
  let C := R*(R*(W^2/R^200))
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ C ?_).trans ?_)
  · intro m hm
    obtain ⟨hm,hm'⟩ := mem_Ioc.mp hm
    have hm'' := (Nat.le_floor_iff (by positivity : (0:ℝ) ≤ R^100)).mp hm'
    rw [norm_mul,norm_mul,norm_pow,norm_I,one_pow,one_mul]
    exact mul_le_mul (L.bounds.crude (length_pos Q (Real.exp_pos _)) _)
      (short_mode L U₀ hf hN h₂ hx ht hm hm'' _
        (correction_le _ _ _ _ _ m)) (norm_nonneg _) L.scale.rp.le
  rw [nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : (0:ℝ) ≤ R^100))
    (by dsimp [C];positivity : 0 ≤ C)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (U₀.totient L.scale) (by positivity))
  unfold C
  field_simp
  exact le_rfl
omit [NeZero r] in
lemma read_error (hf : Form N k ξ f) (hnq : q^2 ∣ r) {x t : ℝ}
    (hx : Real.exp x = W^4) :
    ‖sampled j₀ Q k f (Real.exp x) x t -
      avg (units Q) (fun d => clipped hN hq j₀ U₀.toModulus.base ξ k f (Real.exp x) R d *
        wave (base k f x t) (d⁻¹).val)‖ ≤ 1/W^85 := by
  rw [sampled,avg_sub]
  apply avg_bound units_ne
  intro d _
  rw [← sub_mul,norm_mul]
  have := L.scale.wp
  have := L.scale.rp
  refine (mul_le_mul (clip_bound L U₀ hN hq j₀ hf hnq hx d)
    (wave_bound _ (L.mass_le hx t)) (norm_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    L.scale.rp.le L.le 3) (by positivity : 0 ≤ W^2)) (by positivity : 0 ≤ 1/W^90)).trans_eq ?_
  field_simp
omit [NeZero r] in
theorem sample_bound (hf : Form N k ξ f) (h₂ : N^2 ∣ r) (hnq : q^2 ∣ r) {x t : ℝ}
    (hx : Real.exp x = W^4) (ht : |t| ≤ R) :
    ‖sampled j₀ Q k f (Real.exp x) x t‖ ≤ 1/R^84 := by
  have hN' : N ∣ r := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans h₂
  have hq : q ∣ r := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hnq
  have he := read_error L U₀ hN' hq j₀ hf hnq (t:=t) hx
  have hh := short_piece L U₀ hN' hq j₀ hf h₂ hx ht
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add he hh).trans ?_)
  have := L.scale.wp
  have := L.scale.rp
  refine (add_le_add (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ L.scale.rp.le L.le 85)) (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ L.scale.r1 (by decide : 85 ≤ 98)))).trans ?_
  field_simp
  linarith [L.scale.large]
end GLPrime.Eisen.Heat
end
end

-- Heat.Long
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
variable [NeZero Q] (L : Range k f W R η j ε) (U₀ : Band W R r p Q)
def extent (W R : ℝ) := W^4*R^2
def box (W R : ℝ) := Ioc 0 ⌊extent W R⌋₊
def second (W R : ℝ) (r : ℕ) [NeZero r] (g : ℕ → ℂ) (u : ZMod Q) :=
  ∑ n ∈ box W R, g n * (mask (n:ZMod r) * stdAddChar (u*(n:ZMod Q)))
structure Extra (W R ε : ℝ) : Prop where
  decay : ∃ v : ℝ, 30 ≤ v ∧ W^2 ≤ R^v ∧ Osc.directCost (1/2+ε+v) ≤ R
lemma extra_ready (hδ : 0 < c) (ε : ℝ) :
    ∀ᶠ W : ℝ in atTop, Extra W (W^c) ε := by
  let v := 30+2/c
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop hδ).eventually
    (eventually_ge_atTop (Osc.directCost (1/2+ε+v)))] with W hW h
  refine ⟨v,by dsimp [v];linarith [show 0 < 2/c by positivity],?_,h⟩
  rw [← Real.rpow_mul (by linarith : 0 ≤ W),← Real.rpow_natCast W 2]
  exact Real.rpow_le_rpow_of_exponent_le hW (by dsimp [v];field_simp;linarith)
include L
omit [NeZero Q] in
lemma positive : 0 < extent W R := mul_pos (pow_pos L.scale.wp _) (pow_pos L.scale.rp _)
omit [NeZero Q] in
lemma tail_cost {x v : ℝ} (hx : Real.exp x = W^4) (hv : 30 ≤ v) (hw : W^2 ≤ R^v) :
    R * (Real.exp x)^(1/2+ε+v) * (extent W R)^(1+ε-(1/2+(1/2+ε+v))) * R ≤ 1/R^25 := by
  have := L.scale.wp
  have := L.scale.rp
  have hh : R^30 ≤ R^v := by
    rw [← Real.rpow_natCast R 30]
    exact Real.rpow_le_rpow_of_exponent_le L.scale.r1 (by push_cast;exact hv)
  have hs : Real.sqrt (W^4) = W^2 := by
    rw [show W^4 = (W^2)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [hx,show 1+ε-(1/2+(1/2+ε+v)) = -v by ring,Real.rpow_neg (positive L).le,
    extent,Real.mul_rpow (by positivity) (by positivity),Real.rpow_add (by positivity),
    Real.rpow_add (by positivity),← Real.sqrt_eq_rpow,hs,
    ← Real.rpow_natCast_mul L.scale.rp.le,mul_comm ((2:ℕ):ℝ),
    Real.rpow_mul_natCast L.scale.rp.le]
  field_simp
  refine le_trans ?_ (by rw [sq (R^v)];exact mul_le_mul hw hh (by positivity) (by positivity) :
    W^2*R^30 ≤ (R^v)^2)
  have hp := mul_le_mul_of_nonneg_left L.scale.small (by positivity : 0 ≤ R^27 * W^2)
  ring_nf at hp ⊢
  refine hp.trans ?_
  gcongr
  · exact L.scale.r1
  · decide
lemma adjoint_tail {x t : ℝ} (hx : Real.exp x = W^4) (hd : Extra W R ε) (u : ZMod Q) :
    ‖wave (base k f x t) u - second W R Q (base k f x t) u‖ ≤ 1/R^25 := by
  have := L.scale.wp
  have := L.scale.rp
  obtain ⟨v,hv₀,hw,he⟩ := hd.decay
  refine le_trans (Osc.truncate_sum (g:=fun n => base k f x t n *
    (mask (n:ZMod Q) * stdAddChar (u*(n:ZMod Q)))) L.data.mass (positive L)
    (by linarith : 1+ε ≤ 1/2+(1/2+ε+v)) (by positivity : 0 ≤ R*(Real.exp x)^(1/2+ε+v))
    ?_ ?_) (tail_cost L hx hv₀ hw)
  · rw [base,Osc.zero,zero_mul]
  intro i hi
  have hv : 0 < i := by exact_mod_cast (lt_trans (positive L) hi)
  rw [norm_mul,norm_mul,Delta.norm_e,mul_one]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Osc.mask_norm _)).trans
    ((Osc.direct_terms k f x t (1/2+ε+v) hv).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (Osc.load_nn _ _ _)
variable [NeZero r]
lemma second_norm {x t : ℝ} (hx : Real.exp x = W^4) (u : ZMod Q) :
    ‖second W R r (base k f x t) u‖ ≤ W^2*R^3 := by
  refine (norm_sum_le _ _).trans (le_trans ?_ ((L.mass_le hx t).bound ⌊extent W R⌋₊))
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul,norm_mul,Delta.norm_e,mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (Osc.mask_norm _)
include U₀
lemma difference {x t : ℝ} (hx : Real.exp x = W^4) (u : ZMod Q) :
    ‖second W R Q (base k f x t) u - second W R r (base k f x t) u‖ ≤ 1/R^25 := by
  rw [second,second,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ ((Osc.prime_loss U₀ L.scale L.data hx t).bound ⌊extent W R⌋₊))
  refine sum_le_sum fun i _ => ?_
  rw [Osc.mask_split U₀.toModulus i,Osc.select]
  split
  · rw [zero_mul,mul_zero,zero_sub,norm_neg,norm_mul,norm_mul,Delta.norm_e,mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (Osc.mask_norm _)
  rw [sub_self]
lemma second_close {x t : ℝ} (hx : Real.exp x = W^4) (hd : Extra W R ε)
    (u : ZMod Q) :
    ‖wave (base k f x t) u - second W R r (base k f x t) u‖ ≤ 2/R^25 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (adjoint_tail L hx hd u) (difference L U₀ hx u)).trans_eq ?_)
  ring
end GLPrime.Eisen.Heat
end
end

-- Heat.Finite
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Heat
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
variable [NeZero Q] (L : Range k f W R η j ε) (U₀ : Band W R r p Q)
variable [NeZero q] [NeZero r] (hN : N ∣ r) (hq : q ∣ r) (j₀ : ZMod q)
def poly (S : Finset ℕ) (f : ℕ → ℂ) (u : ZMod Q) :=
  ∑ i ∈ S, f i * stdAddChar (u*(i:ZMod Q))
def leaf (k : ℕ) (f : ℕ → ℂ) (X : ℝ) (n : ℕ) :=
  mode k f X n * stdAddChar (j₀*(n:ZMod q))
def stem (r : ℕ) [NeZero r] (g : ℕ → ℂ) (n : ℕ) := g n * mask (n:ZMod r)
omit [NeZero q] in
lemma second_eq (u : ZMod Q) :
    second W R r g u = poly (box W R) (stem r g) u := by
  simp only [second,poly,stem,mul_assoc]
include L
omit [NeZero q] [NeZero Q] [NeZero r] in
lemma direct_narrow (hf : Form N k ξ f) (hX : X = W^4) (α : ℝ) :
    ‖read k f X α - ∑ n ∈ box W R, mode k f X n * phase α n‖ ≤ 1/W^90 := by
  have := L.scale.wp
  have hx : 0 < X := by rw [hX];positivity
  have hh : X*R ≤ extent W R := by
    rw [hX,extent]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ L.scale.r1 (by decide)) (by positivity)
  refine (truncate hx L.scale.rp hh (mode_sum hf hx α) (by rw [mode_zero hf,zero_mul])
    (fun n => ?_)).trans (L.error hx hX.le)
  rw [norm_mul,phase_norm,mul_one]
  exact L.bounds.mode_le _ hx n
omit [NeZero r] in
lemma uniform (hf : Form N k ξ f) (hX : X = W^4) (u : ZMod Q) :
    ‖poly (box W R) (leaf j₀ k f X) u‖ ≤ R^2 := by
  have := L.scale.wp
  have hx : 0 < X := by rw [hX];positivity
  have h := direct_narrow L hf hX (j₀.val/q + u.val/Q)
  rw [norm_sub_rev] at h
  simp only [phase_add,phase_residue,← mul_assoc] at h
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add h (L.bounds.read_le _ hx _)).trans ?_)
  have he : 1/W^90 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ L.scale.one)
  nlinarith [L.scale.large]
include U₀ hq
omit [NeZero r] in
lemma first_close (hf : Form N k ξ f) (hX : X = W^4) (d : (ZMod Q)ˣ) :
    ‖atRes k f X (center j₀ d) - poly (box W R) (leaf j₀ k f X) (-(d⁻¹).val)‖ ≤ 1/W^90 := by
  have h := direct_narrow L hf hX ((center j₀ d).val/Q)
  have hq' := hq.trans U₀.toModulus.base
  conv at h =>
    enter [1,1,2,2,n]
    rw [phase_residue,center,add_mul,AddChar.map_add_eq_mul,raised_nat hq',mul_comm (stdAddChar _),← mul_assoc]
  exact h
lemma product_close (hf : Form N k ξ f) {x t : ℝ} (hx : Real.exp x = W^4)
    (hd : Extra W R ε) (d : (ZMod Q)ˣ) :
    ‖poly (box W R) (leaf j₀ k f (Real.exp x)) (-(d⁻¹).val) *
      poly (box W R) (stem r (base k f x t)) (d⁻¹).val -
      atRes k f (Real.exp x) (center j₀ d) * wave (base k f x t) (d⁻¹).val‖ ≤ 1/R^22 := by
  have := L.scale.wp
  have := L.scale.rp
  rw [← second_eq,norm_sub_rev,show ∀ a b c d : ℂ, a*b-c*d = a*(b-d)+(a-c)*d from
    fun a b c d => by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul (L.bounds.read_le _ (Real.exp_pos x) _)
    (second_close L U₀ hx hd _) (norm_nonneg _) L.scale.rp.le)
    (mul_le_mul (first_close L U₀ hq j₀ hf hx d) (second_norm L hx _)
      (norm_nonneg _) (by positivity))).trans ?_
  have he : 1/W^90 * (W^2*R^3) ≤ 1/R^24 := by
    field_simp
    exact (L.scale.below (by decide : 27 ≤ 2400)).trans (le_self_pow₀ L.scale.one (by decide))
  refine (add_le_add (le_refl _) he).trans ?_
  field_simp
  nlinarith [L.scale.large]
omit hq [NeZero q] [NeZero r] L U₀ in
lemma inv_avg (F : ZMod Q → ℂ) :
    avg (units Q) (fun d => F d.val) = avg (units Q) (fun d => F (d⁻¹).val) := by
  unfold avg units
  congr 1
  exact (Equiv.sum_comp (Equiv.inv (ZMod Q)ˣ) (fun d => F d.val)).symm
omit hq in
theorem finite_bound (hf : Form N k ξ f) (h₂ : N^2 ∣ r) (hnq : q^2 ∣ r)
    {x t : ℝ} (hx : Real.exp x = W^4) (ht : |t| ≤ R) (hd : Extra W R ε) :
    ‖avg (units Q) (fun d => poly (box W R) (leaf j₀ k f (Real.exp x)) (-d.val) *
      poly (box W R) (stem r (base k f x t)) d.val)‖ ≤ 1/R^21 := by
  have hq' : q ∣ r := (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hnq
  have hs := sample_bound L U₀ j₀ hf h₂ hnq hx ht
  rw [inv_avg (fun u => poly (box W R) (leaf j₀ k f (Real.exp x)) (-u) *
    poly (box W R) (stem r (base k f x t)) u)]
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add (show _ ≤ 1/R^22 from ?_) hs).trans ?_)
  · rw [sampled,avg_sub]
    exact avg_bound units_ne (fun d _ => product_close L U₀ hq' j₀ hf hx hd d)
  have := L.scale.rp
  refine (add_le_add (le_refl _) (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ L.scale.r1 (by decide : 22 ≤ 84)))).trans ?_
  field_simp
  linarith [L.scale.large]
end GLPrime.Eisen.Heat
end
end

-- Box.Ramanujan
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Box
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
variable [NeZero Q] (U₀ : Band W R r p Q) (σ : Scale W R η j ε)
def ram (Q : ℕ) [NeZero Q] (b : ℤ) :=
  avg (units Q) fun d => stdAddChar ((b:ZMod Q)*d.val)
lemma ram_one (Q : ℕ) [NeZero Q] : ram Q 0 = 1 := by
  simp only [ram,Int.cast_zero,zero_mul,AddChar.map_zero_eq_one]
  exact Heat.avg_const Heat.units_ne _
lemma ram_norm (b : ℤ) : ‖ram Q b‖ ≤ 1 :=
  Heat.avg_bound Heat.units_ne fun _ _ => (Delta.norm_e _).le
lemma ram_eq (b : ℤ) :
    ram Q b = Rankin.phaseSum (1 : DirichletCharacter ℂ Q) b / Q.totient := by
  rw [ram,avg,Heat.units_card,units,Rankin.phaseSum,Rankin.via_units _ (by
    intro a ha
    rw [MulChar.map_nonunit _ ha,mul_zero])]
  simp only [MulChar.one_apply_coe,mul_one]
include U₀ σ
lemma phi_lower : W^2*R^29 ≤ (Q.totient:ℝ) := by
  have hc := (U₀.prime.coprime_iff_not_dvd.mpr U₀.cop).symm
  have hr := Nat.totient_pos.mpr U₀.toModulus.base_pos
  have hv := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) σ.one)
    (one_le_pow₀ (n:=29) σ.r1)
  have hm : W^2*R^29 + 1 ≤ p := by
    refine le_trans ?_ U₀.low
    rw [show W^2 * R^30 = W^2 * R^29 * R by ring]
    nlinarith [σ.large]
  rw [U₀.eq,Nat.totient_mul hc,Nat.totient_prime U₀.prime,Nat.cast_mul,
    Nat.cast_sub U₀.prime.one_le,Nat.cast_one]
  exact (show W^2 * R^29 ≤ (p:ℝ)-1 by linarith).trans
    (le_mul_of_one_le_left (by linarith) (by exact_mod_cast hr))
omit σ in
lemma cast_aux (hb : ¬ (p:ℤ) ∣ b') : ¬ p ∣ (b':ZMod Q).val := by
  intro he
  have hx := congrArg (ZMod.castHom U₀.toModulus.aux (ZMod p)) (ZMod.natCast_zmod_val (b':ZMod Q))
  rw [map_intCast,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr he] at hx
  apply hb
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact hx.symm
lemma ram_small (hb : ¬ (p:ℤ) ∣ b') : ‖ram Q b'‖ ≤ 1/(W^2*R^28) := by
  have := σ.wp
  have := σ.rp
  have hc : (1 : DirichletCharacter ℂ Q).FactorsThrough r :=
    ⟨U₀.toModulus.base,1,(map_one _).symm⟩
  rw [ram_eq,norm_div,Complex.norm_natCast]
  have ht := phi_lower U₀ σ
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) ht) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right ((Delta.lower_gauss U₀.toModulus hc (cast_aux U₀ hb)).trans
    U₀.width) (by positivity)).trans ((by ring : R*(W^2*R^28) = W^2*R^29).le.trans ht)
end GLPrime.Eisen.Box
end
end

-- Box.Primes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Box
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
variable (L : Heat.Range k f W R η j ε)
def mass (W R : ℝ) := W^2*R^30
def pool (W R : ℝ) :=
  Nat.primesLE ⌊mass W R * R⌋₊ \ Ioc 0 ⌊mass W R⌋₊
structure Level (r : ℕ) (R : ℝ) : Prop where
  positive : 0 < r
  width : (r:ℝ) ≤ R
  even : 16 ∣ r
  powerful : ∀ p, p.Prime → p ∣ r → p^2 ∣ r
include L
lemma mass_large : R ≤ mass W R := by
  have := L.scale.rp
  exact (le_self_pow₀ L.scale.r1 (by decide : (30:ℕ) ≠ 0)).trans
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ L.scale.one))
lemma limit_log {n : ℕ} (hn : n ≤ ⌊mass W R * R⌋₊) (hn' : 0 < n) :
    Real.log n ≤ R/16 := by
  have := L.scale.wp
  have := L.scale.rp
  have hmax : (n:ℝ) ≤ W^3 := by
    refine ((Nat.le_floor_iff (by unfold mass;positivity)).mp hn).trans ?_
    rw [mass,mul_assoc,← pow_succ]
    exact (mul_le_mul_of_nonneg_left (L.scale.below (by decide : 31 ≤ 2400)) (by positivity)).trans_eq
      (by ring)
  have hW := (Real.log_le_iff_le_exp (by positivity)).mpr L.far
  rw [Real.log_pow] at hW
  refine (Real.log_le_log (by positivity) hmax).trans ?_
  rw [Real.log_pow]
  push_cast at hW ⊢
  linarith
lemma enough : mass W R ≤ ((pool W R).card:ℝ) := by
  let n := ⌊mass W R * R⌋₊
  have hc := mass_large L
  have hr := L.scale.large
  have := L.scale.rp
  have hp : 100 ≤ mass W R := hr.trans hc
  have hn : mass W R * R ≤ 2*n := by
    have he := Nat.lt_floor_add_one (mass W R * R)
    change mass W R * R < n + 1 at he
    nlinarith
  have h4 : 4 ≤ n := by exact_mod_cast (show (4:ℝ) ≤ n by nlinarith)
  have hi : 2*mass W R ≤ ((Nat.primesLE n).card:ℝ) := by
    rw [Nat.primesLE_card_eq_primeCounting]
    refine le_trans ?_ (Chebyshev.pi_ge_of_four_le h4)
    rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))]
    have he := limit_log L (le_refl n) (by omega)
    have ht := Real.log_two_gt_d9
    nlinarith [mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ mass W R)]
  have he : (Nat.primesLE n).card ≤ (pool W R).card + (Ioc 0 ⌊mass W R⌋₊).card :=
    card_le_card_sdiff_add_card
  rw [Nat.card_Ioc,Nat.sub_zero] at he
  have hm : 0 ≤ mass W R := by linarith
  have ht : ((Nat.primesLE n).card:ℝ) ≤ (pool W R).card + (⌊mass W R⌋₊:ℝ) := by exact_mod_cast he
  linarith [Nat.floor_le hm]
lemma pool_ne : (pool W R).Nonempty := by
  have h := L.scale.rp.trans_le ((mass_large L).trans (enough L))
  exact card_pos.mp (by exact_mod_cast h)
omit L in
lemma pool_prime (h : p ∈ pool W R) : p.Prime :=
  Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
omit L in
lemma strict_low (h : p ∈ pool W R) : mass W R < p := by
  have hp := (pool_prime h).pos
  exact Nat.floor_lt' hp.ne' |>.mp
    (lt_of_not_ge (fun hv => (mem_sdiff.mp h).2 (mem_Ioc.mpr ⟨hp,hv⟩)))
lemma band (h : p ∈ pool W R) (hl : Level r R) : Band W R r p (r*p) := by
  have hp := pool_prime h
  have := L.scale.rp
  have hlo := strict_low h
  have hu := Nat.le_of_mem_primesLE (mem_sdiff.mp h).1
  have hmax : (p:ℝ) ≤ mass W R * R :=
    (Nat.le_floor_iff (by unfold mass;positivity)).mp hu
  have he : ¬ p ∣ r := by
    intro hh
    have hv : (p:ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd hl.positive hh
    linarith [hl.width,mass_large L]
  exact ⟨⟨rfl,hp,he,hl.even,hl.powerful⟩,hlo.le,hmax.trans_eq (by unfold mass;ring),hl.width⟩
end GLPrime.Eisen.Box
end
end

-- Box.Exceptions
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Box
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
variable (L : Heat.Range k f W R η j ε)
def faults (S : Finset ℕ) (b : ℤ) := S.filter (fun p : ℕ => (p:ℤ) ∣ b)
def weight (Q : ℕ) (b : ℤ) :=
  if h : Q = 0 then (0:ℂ) else
    letI : NeZero Q := ⟨h⟩
    ram Q b
lemma w_eq (b : ℤ) [NeZero Q] : weight Q b = ram Q b := by
  simp only [weight,dite_eq_right (NeZero.ne Q)]
def kernel (S : Finset ℕ) (r : ℕ) (b : ℤ) := avg S (fun p => weight (r*p) b)
include L
lemma kernel_one (h : Level r R) : kernel (pool W R) r 0 = 1 := by
  refine (Heat.avg_congr ?_).trans (Heat.avg_const (pool_ne L) 1)
  intro p hp
  let _ : NeZero (r*p) := ⟨(Nat.mul_pos h.positive (pool_prime hp).pos).ne'⟩
  rw [w_eq,ram_one]
lemma window : extent W R ≤ W^6 := by
  have := L.scale.rp
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ L.scale.rp.le L.le 2)
    (by positivity : 0 ≤ W^4)).trans_eq (by ring)
lemma few (hb : b' ≠ 0) (hi : (b'.natAbs:ℝ) ≤ extent W R) :
    (faults (pool W R) b').card ≤ 3 := by
  let T := faults (pool W R) b'
  have hn : b'.natAbs ≠ 0 := by omega
  have hs : T ⊆ b'.natAbs.primeFactors := by
    intro p hp
    obtain ⟨h,⟨a,ha⟩⟩ := mem_filter.mp hp
    refine Nat.mem_primeFactors.mpr ⟨pool_prime h,?_,hn⟩
    rw [ha,Int.natAbs_mul,Int.natAbs_natCast]
    exact dvd_mul_right p _
  have he : (∏ p ∈ T, p) ∣ b'.natAbs :=
    (prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd _)
  have hu : (∏ p ∈ T, (p:ℝ)) ≤ b'.natAbs := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) he)
  have hw : 1 < W := by linarith [L.le,L.scale.large]
  have hp : (W^2)^T.card ≤ (W^2)^3 := by
    rw [← prod_const]
    refine (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) ?_).trans
      (hu.trans ((hi.trans (window L)).trans_eq (by ring)))
    intro p hm
    exact (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ L.scale.r1)).trans
      (strict_low (mem_filter.mp hm).1).le
  exact (pow_le_pow_iff_right₀ (one_lt_pow₀ hw (by decide))).mp hp
lemma major (h : Level r R) (b : ℤ) :
    ‖∑ p ∈ pool W R, weight (r*p) b‖ ≤
      (faults (pool W R) b).card + ((pool W R).card:ℝ) * (1/(W^2*R^28)) := by
  have := L.scale.wp
  have := L.scale.rp
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ p ∈ pool W R,
    ((if (p:ℤ) ∣ b then 1 else 0) + 1/(W^2*R^28))) ?_ ?_)
  · refine sum_le_sum fun p hp => ?_
    let _ : NeZero (r*p) := ⟨(Nat.mul_pos h.positive (pool_prime hp).pos).ne'⟩
    rw [w_eq]
    split
    · exact (ram_norm b).trans (le_add_of_nonneg_right (by positivity))
    next ht => rw [zero_add]; exact ram_small (band L hp h) L.scale ht
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
  exact le_rfl
lemma kernel_bound (h : Level r R) (hb : b' ≠ 0)
    (hi : (b'.natAbs:ℝ) ≤ extent W R) :
    ‖kernel (pool W R) r b'‖ ≤ 1/(W^2*R^27) := by
  have := L.scale.wp
  have := L.scale.rp
  have ht : 0 < ((pool W R).card:ℝ) := by exact_mod_cast (pool_ne L).card_pos
  have hs : W^2*R^28 ≤ ((pool W R).card:ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ L.scale.r1 (by decide : 28 ≤ 30))
      (by positivity : 0 ≤ W^2)).trans (enough L)
  rw [kernel,Heat.avg,norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (major L h b') ht.le).trans ?_
  rw [add_div,mul_div_cancel_left₀ _ ht.ne']
  have ha : ((faults (pool W R) b').card:ℝ) / (pool W R).card ≤ 3/(W^2*R^28) := by
    have hf : ((faults (pool W R) b').card:ℝ) ≤ 3 := by exact_mod_cast few L hb hi
    gcongr
  refine (add_le_add ha (le_refl _)).trans ?_
  field_simp
  linarith [L.scale.large]
end GLPrime.Eisen.Box
end
end

-- Box.Energy
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Box
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
variable [NeZero Q] {ι : Type*}
def wave (A : Finset ι) (v : ι → ZMod Q) (h : ι → ℂ) (u : ZMod Q) :=
  ∑ i ∈ A, h i * stdAddChar (u*v i)
lemma inner_sum (a b : ZMod Q) (x y : ℂ) :
    (∑ u : ZMod Q, x * stdAddChar (u*a) * conj (y * stdAddChar (u*b))) =
    if a = b then Q * x * conj y else 0 := by
  have h (u : ZMod Q) : x * stdAddChar (u*a) * conj (y * stdAddChar (u*b)) =
      x * conj y * stdAddChar (u*(a-b)) := by
    rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,map_mul (starRingEnd ℂ)]
    ring
  simp_rw [h]
  rw [← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q),ZMod.card]
  by_cases he : a = b <;> simp [sub_eq_zero,he]; ring
lemma energy_aux (A : Finset ι) (v : ι → ZMod Q) (h : ι → ℂ)
    (hv : Set.InjOn v (↑A)) :
    (∑ u : ZMod Q, wave A v h u * conj (wave A v h u)) =
      Q * ∑ i ∈ A, h i * conj (h i) := by
  simp only [wave,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  simp_rw [inner_sum]
  rw [sum_eq_single_of_mem i hi,ite_eq_left rfl,mul_assoc]
  intro j hj hji
  exact ite_eq_right (fun e => hji (hv hj hi e))
lemma energy (A : Finset ι) (v : ι → ZMod Q) (h : ι → ℂ)
    (hv : Set.InjOn v (↑A)) :
    (∑ u : ZMod Q, ‖wave A v h u‖^2) = (Q:ℝ) * ∑ i ∈ A, ‖h i‖^2 := by
  apply Complex.ofReal_injective
  simp only [ofReal_sum,ofReal_mul,ofReal_natCast,ofReal_pow,← Complex.mul_conj']
  exact energy_aux A v h hv
lemma product_energy (A : Finset ι) (v : ι → ZMod Q) (h : ι → ℂ)
    (hv : Set.InjOn v (↑A))
    (hf : ∀ u : ZMod Q, ‖poly S F u‖ ≤ D)
    (hs : Set.InjOn (fun n : ℕ => (n:ZMod Q)) (↑S))
    (eq : ∀ u, wave A v h u = poly S F (-u) * poly S G u) :
    (∑ i ∈ A, ‖h i‖^2) ≤ D^2 * ∑ i ∈ S, ‖G i‖^2 := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast NeZero.pos Q : 0 < (Q:ℝ))
  rw [← energy A v h hv,mul_left_comm,← energy S (fun n => (n:ZMod Q)) G hs,mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [eq,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf _) 2) (sq_nonneg _)
end GLPrime.Eisen.Box
end
end

-- Box.Correlation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Box
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
def differences (d : ℕ) := Icc (-(d:ℤ)) (d:ℤ)
def corr (S : Finset ℕ) (F G : ℕ → ℂ) (b : ℤ) :=
  ∑ m ∈ S, ∑ n ∈ S, if (n:ℤ)-m = b then F m * G n else 0
lemma zero_mem : (0:ℤ) ∈ differences d := mem_Icc.mpr (by omega)
lemma card_diff : (differences d).card = 2*d+1 := by
  rw [differences,Int.card_Icc]
  omega
lemma corr_diag : corr S F G 0 = ∑ n ∈ S, F n * G n := by
  refine sum_congr rfl fun m hm => ?_
  rw [sum_eq_single_of_mem m hm,ite_eq_left (by omega)]
  intro n _ hn
  rw [ite_eq_right (by omega)]
lemma corr_sum (F G : ℕ → ℂ) (v : ℤ → ℂ) :
    (∑ b ∈ differences d, corr (Ioc 0 d) F G b * v b) =
    ∑ m ∈ Ioc 0 d, ∑ n ∈ Ioc 0 d, F m * G n * v ((n:ℤ)-m) := by
  simp only [corr,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hv : (n:ℤ)-m ∈ differences d := by
    rw [differences,mem_Icc]
    rw [mem_Ioc] at hm hn
    omega
  rw [sum_eq_single_of_mem _ hv,ite_eq_left rfl]
  intro y _ hy
  rw [ite_eq_right (Ne.symm hy),zero_mul]
lemma corr_wave [NeZero Q] (F G : ℕ → ℂ) (u : ZMod Q) :
    wave (differences d) (fun i : ℤ => (i:ZMod Q)) (corr (Ioc 0 d) F G) u =
    poly (Ioc 0 d) F (-u) * poly (Ioc 0 d) G u := by
  rw [wave,corr_sum,poly,poly,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,mul_sub,sub_eq_add_neg,
    AddChar.map_add_eq_mul,neg_mul]
  ring
lemma inj_diff : Set.InjOn (fun i : ℤ => (i:ZMod (2*d+1))) (↑(differences d)) := by
  intro x hx y hy he
  have h : (2*d+1) ∣ (y-x).natAbs := Int.natCast_dvd_natCast.mp
    (Int.dvd_natAbs.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he))
  simp only [mem_coe,differences,mem_Icc] at hx hy
  by_contra hh
  have := Nat.le_of_dvd (by omega : 0 < (y-x).natAbs) h
  omega
lemma inj_input : Set.InjOn (fun i : ℕ => (i:ZMod (2*d+1))) (↑(Ioc 0 d)) := by
  intro x hx y hy he
  simp only [mem_coe,mem_Ioc] at hx hy
  have hs := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
  rwa [Nat.mod_eq_of_lt (by omega : x < 2*d+1),Nat.mod_eq_of_lt (by omega : y < 2*d+1)] at hs
lemma corr_energy (F G : ℕ → ℂ) (hf : ∀ u : ZMod (2*d+1), ‖poly (Ioc 0 d) F u‖ ≤ D) :
    (∑ b ∈ differences d, ‖corr (Ioc 0 d) F G b‖^2) ≤ D^2 * ∑ n ∈ Ioc 0 d, ‖G n‖^2 :=
  product_energy _ _ _ inj_diff hf inj_input (corr_wave F G)
end GLPrime.Eisen.Box
end
end

-- Box.Extract
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Box
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
variable (L : Heat.Range k f W R η j ε)
lemma average_poly [NeZero Q] (d : ℕ) (F G : ℕ → ℂ) :
    (∑ b ∈ differences d, corr (Ioc 0 d) F G b * weight Q b) =
      avg (units Q) (fun u => poly (Ioc 0 d) F (-u.val) * poly (Ioc 0 d) G u.val) := by
  simp_rw [w_eq,ram,← Heat.avg_mul,← Heat.avg_sum]
  apply Heat.avg_congr
  intro a _
  rw [← corr_wave,wave]
  exact sum_congr rfl fun i _ => by rw [mul_comm (i:ZMod Q)]
lemma average_corr (d : ℕ) (F G : ℕ → ℂ) (S : Finset ℕ) (r : ℕ) :
    (∑ b ∈ differences d, corr (Ioc 0 d) F G b * kernel S r b) =
    avg S (fun p => ∑ b ∈ differences d, corr (Ioc 0 d) F G b * weight (r*p) b) := by
  simp_rw [kernel,← Heat.avg_mul,← Heat.avg_sum]
include L
lemma corr_l1 (F G : ℕ → ℂ)
    (hf : ∀ u : ZMod (2*⌊extent W R⌋₊+1), ‖poly (box W R) F u‖ ≤ R^2)
    (hg : (∑ n ∈ box W R, ‖G n‖^2) ≤ R^6) :
    (∑ b ∈ differences ⌊extent W R⌋₊, ‖corr (box W R) F G b‖) ≤ W^2*R^7 := by
  have := L.scale.rp
  have he := corr_energy F G hf
  have hw : 1 ≤ extent W R := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ L.scale.one) (one_le_pow₀ L.scale.r1)
  have hc : ((differences ⌊extent W R⌋₊).card:ℝ) ≤ W^4*R^4 := by
    rw [card_diff]
    push_cast
    have hp : 3 ≤ R^2 := by nlinarith [L.scale.large]
    have hh : 3*extent W R ≤ W^4*R^4 := by
      refine (mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ extent W R)).trans_eq ?_
      unfold extent; ring
    linarith [Nat.floor_le (zero_le_one.trans hw)]
  have hs := sum_mul_sq_le_sq_mul_sq (differences ⌊extent W R⌋₊) (fun _ => (1:ℝ))
    (fun b => ‖corr (box W R) F G b‖)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] at hs
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ W^2*R^7)
  refine hs.trans (le_trans (mul_le_mul hc (he.trans (mul_le_mul_of_nonneg_left hg
    (by positivity))) (by positivity) (by positivity)) (by ring_nf;exact le_rfl))
lemma offdiag (h : Level r R) (F G : ℕ → ℂ)
    (hf : ∀ u : ZMod (2*⌊extent W R⌋₊+1), ‖poly (box W R) F u‖ ≤ R^2)
    (hg : (∑ n ∈ box W R, ‖G n‖^2) ≤ R^6) :
    ‖(∑ b ∈ differences ⌊extent W R⌋₊, corr (box W R) F G b * kernel (pool W R) r b) -
      ∑ n ∈ box W R, F n * G n‖ ≤ 1/R^20 := by
  have := L.scale.rp
  have := L.scale.wp
  let d := ⌊extent W R⌋₊
  have ha : ∑ b ∈ differences d, (if b = 0 then corr (box W R) F G b else 0) =
      ∑ n ∈ box W R, F n * G n := by
    rw [sum_ite_eq' _ 0,ite_eq_left zero_mem,corr_diag]
  rw [← ha,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ b ∈ differences d,
    ‖corr (box W R) F G b‖ * (1/(W^2*R^27))) ?_ ?_)
  · refine sum_le_sum fun b hb => ?_
    by_cases h0 : b = 0
    · rw [h0,ite_eq_left rfl,kernel_one L h,mul_one,sub_self,norm_zero]
      positivity
    rw [ite_eq_right h0,sub_zero,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply kernel_bound L h h0
    apply (Nat.le_floor_iff (Heat.positive L).le).mp
    rw [differences,mem_Icc] at hb
    change b.natAbs ≤ d
    omega
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (corr_l1 L F G hf hg) (by positivity)).trans_eq ?_
  field_simp
end GLPrime.Eisen.Box
end
end

-- Box.Moment
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Box
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP Complex
open Osc (Data Scale Band L1)
open Delta (Modulus mask base)
open Real (log)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ} {r : ℕ}
variable {X Y T D E R H K B U M W c η ε ρ θ α β : ℝ}
open Heat (avg units poly box extent leaf stem)
variable {S T : Finset ℕ} {F G : ℕ → ℂ} {b' : ℤ}
variable (L : Heat.Range k f W R η j ε)
open Adjoint (A weights)
open Osc (loadAt Budget)
open GLPrime.Line.Series (divisor_summable divisor_bound)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
def clean (P : ℕ) (k : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  if n.Coprime P then (A k f n)^2 else 0
def regular (P : ℕ) (k : ℕ) (f : ℕ → ℂ) :=
  ∀ p : ℕ, p.Prime → p.Coprime P → ∀ i : ℕ, wt k f (p^i) ≤ (i+1:ℝ)^2
lemma regular_exists (hf : Form N k ξ f) :
    ∃ P : ℕ, 0 < P ∧ N ∣ P ∧ 4 ∣ P ∧ regular P k f := by
  obtain ⟨B,hB⟩ := hf.ramanujan
  refine ⟨N*(4*B.factorial),mul_pos hf.level (mul_pos (by decide) (Nat.factorial_pos _)),
    dvd_mul_right _ _,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,fun p hp hc i =>
    hB p ?_ hp i⟩
  by_contra! h
  exact (hp.coprime_iff_not_dvd.mp hc) (dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos h.le) _) _)
lemma clean_bound (hf : Form N k ξ f) (hP : regular P k f) :
    ∀ n, ‖clean P k f n‖ ≤ tau n ^ 6 := by
  refine divisor_bound ?_ ?_ ?_
  · simp [clean,A,LSeries.convolution_map_zero]
  · intro m n hm
    simp only [clean,Nat.coprime_mul_iff_left,Periodic.A_mul k f hf hm]
    rw [mul_pow]
    split_ifs <;> grind
  intro p hp i
  by_cases hi : i = 0
  · simp [hi,clean,Periodic.A_one k f hf]
  rw [clean]
  split
  next hu =>
    have hc := Nat.Coprime.of_dvd_left (dvd_pow_self _ hi) hu
    have he : ∀ i : ℕ, ‖A k f (p^i)‖ ≤ (i+1:ℝ)^3 := by
      intro j
      induction j with
      | zero => simp [Periodic.A_one k f hf]
      | succ j ih =>
        rw [Periodic.A_step k f hp j]
        refine (norm_sub_le _ _).trans ?_
        rw [weights,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]
        refine (add_le_add (hP p hp hc (j+1)) ih).trans ?_
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (he i) 2).trans_eq (by ring)
  rw [norm_zero]
  positivity
lemma square_budget (hf : Form N k ξ f) (hP : regular P k f) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, Budget (clean P k f) (1+ε) R := by
  let ρ := 1+ε
  have hs : 1 < (ρ:ℂ).re := by rw [Complex.ofReal_re];unfold ρ;linarith
  have hh := (divisor_summable (clean_bound hf hP) hs).norm
  filter_upwards [eventually_ge_atTop (∑' i, ‖LSeries.term (clean P k f) (ρ:ℂ) i‖)] with R hR
  intro n
  refine le_trans ?_ ((hh.sum_le_tsum (Ioc 0 n) fun i _ => norm_nonneg _).trans hR)
  refine sum_le_sum fun i hi => ?_
  rw [LSeries.norm_term_eq,ite_eq_right (mem_Ioc.mp hi).1.ne',Complex.ofReal_re,loadAt]
end GLPrime.Eisen.Box
end
end

-- Climb.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
lemma local_weight (hv : Growth ρ v) (hd : 2*ρ < 1+δ) (hp : p.Prime) :
    Summable (fun i : ℕ => weight δ v (p^i)) := by
  obtain ⟨D,hD,he⟩ := hv
  have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : (p:ℝ)^(2*ρ-(1+δ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hh (by linarith)
  apply Summable.of_nonneg_of_le (fun n => weight_nn _ _ _) _ <|
    (summable_geometric_of_lt_one (by positivity) ht).mul_left (D^2)
  intro i
  have hi : 0 < p^i := pow_pos hp.pos i
  have hr : (0:ℝ) < (p^i:ℕ) := by positivity
  rw [weight]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (he _ hi) 2) (by positivity : 0 ≤ ((p^i:ℕ):ℝ)^(1+δ))).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hr.le,Nat.cast_ofNat,mul_div_assoc,
    ← Real.rpow_sub hr,mul_comm ρ,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_mul_natCast (by positivity),mul_comm (i:ℝ)]
omit [NeZero B] in
lemma clean_energy (hf : Form N k ξ f) (hr : Box.regular P k f) (hd : 0 < δ) :
    Summable (restrict P (weight δ (mark β (A k f)))) := by
  have hv := (GLPrime.Line.Series.divisor_summable (Box.clean_bound hf hr)
    (show 1 < ((1+δ:ℝ):ℂ).re by simpa)).norm
  refine Summable.of_nonneg_of_le (restricted (weight_nn _ _) _) (fun n => ?_) hv
  by_cases hn : n = 0
  · simp [hn,restrict,weight,Adjoint.mark_zero]
  rw [LSeries.norm_term_eq,ite_eq_right hn,Complex.ofReal_re,Box.clean,restrict]
  split
  · rw [norm_pow,weight]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      (Adjoint.mark_norm β _ n) 2) (by positivity)
  simp
omit [NeZero B] in
lemma coeff_mul (hf : Form N k ξ f) (i j : ℕ) (h : i.Coprime j) :
    mark β (A k f) (i*j) = mark β (A k f) i * mark β (A k f) j := by
  simp only [mark,Periodic.A_mul k f hf h,Nat.cast_mul,map_mul]
  ring
omit [NeZero B] in
theorem energy_of_growth (hf : Form N k ξ f) (hd : 0 < δ)
    (hg : Growth ρ (mark β (A k f))) (hh : 2*ρ < 1+δ) :
    Energy δ (mark β (A k f)) := by
  obtain ⟨P,hP,_,_,hr⟩ := Box.regular_exists hf
  exact restore (weight_nn _ _) (by simp [weight,Adjoint.mark_zero])
    (weight_mul _ (coeff_mul β k f hf)) (fun _ hp => local_weight hg hh hp)
    hP (clean_energy β k f hf hr hd)
end GLPrime.Eisen.Climb
end
end

-- Climb.Initial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
open GLPrime.Line.Series (Saving count)
variable {k : ℕ} {L : ℕ} {ξ₀ : DirichletCharacter ℂ L} {c₀ : ℕ → ℂ}
lemma has_saving (hc : Form L k ξ₀ c₀) (hn : ¬HolShift.HasCM c₀)
    [NeZero P] (β : DirichletCharacter ℂ P) :
    ∃ η D : ℝ, η ≤ 1/4 ∧ Saving (mark β (Adjoint.A k c₀)) 0 η D := by
  obtain ⟨η,D,j,hη,hη',hD,he⟩ := Periodic.periodic hc hn
  refine ⟨η,D*(P:ℝ)^j,hη',hη,by linarith,by rw [norm_zero];positivity,fun n _ => ?_⟩
  have hv : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x; simp;omega
  simpa only [GLPrime.Line.Series.count,hv,zero_mul,sub_zero,mark,Periodic.evaluate]
    using he P (NeZero.pos P) β β.norm_le_one n
end GLPrime.Eisen.Hybrid
end
end

-- Climb.Iteration
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
open GLPrime.Line.Series (Saving count)
lemma from_power (hs : Saving v 0 η D) : Growth (1-η) v := by
  have hd := hs.nn
  have hh (m : ℕ) : ‖count v m‖ ≤ D*(m:ℝ)^(1-η) := by
    by_cases hm : m = 0
    · simp only [count,hm,Icc_eq_empty_of_lt (by decide : 0 < (1:ℕ)),sum_empty,norm_zero]
      positivity
    simpa using hs.bound m (Nat.pos_of_ne_zero hm)
  refine ⟨D+D+1,by positivity,fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : ‖count v i‖ ≤ D*((i+1:ℕ):ℝ)^(1-η) := (hh i).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (Nat.cast_le.mpr i.le_succ) (sub_nonneg.mpr hs.small)) hd)
  rw [show v (i+1) = count v (i+1) - count v i by
    unfold count;rw [sum_Icc_succ_top (by omega)];abel]
  refine (norm_sub_le _ _).trans ((add_le_add (hh (i+1)) h).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
variable {β k f}
lemma step (hf : Form N k ξ f) (hb : Base N B β) (hd : 0 < δ) (hu : δ < 1)
    (h : Energy δ (mark β⁻¹ (A k f))) :
    Energy (δ*(7/8)) (mark β⁻¹ (A k f)) :=
  energy_of_growth _ _ _ hf (by positivity) (extraction hf hb hd hu h) (by linarith)
lemma iteration (hf : Form N k ξ f) (hb : Base N B β) (hn : ¬HolShift.HasCM f)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < ε ∧ Energy δ (mark β⁻¹ (A k f)) := by
  obtain ⟨η,D,hη,hs⟩ := Hybrid.has_saving hf hn β⁻¹
  have hp := hs.pos
  have hh : 0 < 1-η := by linarith
  let d := fun j : ℕ => (1-η)*(7/8:ℝ)^j
  have h (j : ℕ) : 0 < d j ∧ d j < 1 ∧ Energy (d j) (mark β⁻¹ (A k f)) := by
    induction j with
    | zero =>
      rw [show d 0 = 1-η by simp [d]]
      exact ⟨hh,by linarith,energy_of_growth _ _ _ hf hh (from_power hs) (by linarith)⟩
    | succ j ih =>
      have he : d (j+1) = d j * (7/8) := by dsimp [d];rw [pow_succ,mul_assoc]
      rw [he]
      exact ⟨mul_pos ih.1 (by norm_num),by linarith [ih.2.1],step hf hb ih.1 ih.2.1 ih.2.2⟩
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa [d] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num)).const_mul (1-η)
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨d j,(h j).1,(h j).2.1,hj,(h j).2.2⟩
theorem final_growth (hf : Form N k ξ f) (hb : Base N B β) (hn : ¬HolShift.HasCM f)
    (hε : 0 < ε) :
    Growth (1/2+ε) (mark β⁻¹ (A k f)) := by
  obtain ⟨δ,hd,hu,hv,hh⟩ := iteration hf hb hn hε
  obtain ⟨D,hD,he⟩ := extraction hf hb hd hu hh
  refine ⟨D,hD,fun n h => (he n h).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast h : (1:ℝ) ≤ n) (by linarith)) hD.le
end GLPrime.Eisen.Climb
end
end

-- Climb.Powers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
open HolShift (absolute absolute_nn HasCM)
open GLPrime.Local
def AtPrime (ρ : ℝ) (p : ℕ) (v : ℕ → ℂ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ i : ℕ, ‖v (p^i)‖ ≤ D * ((p^i:ℕ):ℝ)^ρ
omit [NeZero B] in
lemma AtPrime.of_growth (hg : Growth ρ (mark β v)) (hp : p.Prime) (he : ¬ p ∣ B) :
    AtPrime ρ p v := by
  obtain ⟨D,hD,hd⟩ := hg
  refine ⟨D,hD,fun i => ?_⟩
  have hu := (ZMod.isUnit_iff_coprime (p^i) B).mpr ((hp.coprime_iff_not_dvd.mpr he).pow_left i)
  have h := hd _ (pow_pos hp.pos i)
  have ht : ‖β (p^i:ℕ)‖ = 1 := β.unit_norm_eq_one hu.unit
  rwa [mark,norm_mul,ht,mul_one] at h
lemma unramified_adjoint (hf : Form N k ξ f) (hn : ¬HasCM f) (hp : p.Prime)
    (hd : ¬ p ∣ N) (hε : 0 < ε) : AtPrime (1/2+ε) p (A k f) := by
  obtain ⟨B,hB,hb,β,hβ⟩ := base_exists hf.level hp hd
  let _ : NeZero B := ⟨hB.ne'⟩
  exact AtPrime.of_growth (final_growth hf hβ hn hε) hp hb
lemma monotone_power (hp : p.Prime) (hρ : 0 ≤ ρ) (j : ℕ) :
    ((p^j:ℕ):ℝ)^ρ ≤ ((p^(j+1):ℕ):ℝ)^ρ :=
  Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr
    (Nat.pow_le_pow_right hp.pos (Nat.le_succ _))) hρ
lemma unramified (hf : Form N k ξ f) (hn : ¬HasCM f) (hp : p.Prime)
    (hd : ¬ p ∣ N) (hε : 0 < ε) : AtPrime (1/4+ε) p (normalized k f) := by
  obtain ⟨D,hD,ht⟩ := unramified_adjoint hf hn hp hd (show 0 < 2*ε by positivity)
  have hh (i : ℕ) : ‖normalized k f (p^i)‖^2 ≤
      (2*D+1) * ((p^i:ℕ):ℝ)^(1/2+2*ε) := by
    cases i with
    | zero =>
      simp [normalized,hf.one]
      linarith
    | succ j =>
      have he := Periodic.A_step k f hp j
      have hv := norm_add_le (A k f (p^(j+1))) (A k f (p^j))
      conv_lhs at hv => rw [he,sub_add_cancel,Adjoint.weights,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]
      refine hv.trans ((add_le_add (ht (j+1)) ((ht j).trans (mul_le_mul_of_nonneg_left
        (monotone_power hp (by positivity) j) hD.le))).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨√(2*D+1),by positivity,fun i => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast (by positivity),
    show (1/4+ε)*((2:ℕ):ℝ) = 1/2+2*ε by push_cast;ring]
  exact hh i
end GLPrime.Eisen.Climb
end
end

-- Climb.Quarter
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
open HolShift (absolute absolute_nn HasCM)
open GLPrime.Local
lemma linear_bound (hp : p.Prime) (hρ : 0 < ρ)
    (hv : ∀ i : ℕ, ‖v (p^i)‖ ≤ i+1) : AtPrime ρ p v := by
  obtain ⟨D,hD,hd⟩ := GLPrime.Registry.AllLevel.small_tau hρ
  refine ⟨D,hD,fun i => (hv i).trans ?_⟩
  have ht := hd (p^i) (pow_pos hp.pos i)
  rwa [Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau,Nat.divisors_prime_pow hp,
    card_map,card_range,Nat.cast_add,Nat.cast_one] at ht
lemma ordinary (hf : Form N k ξ f) (hp : p.Prime) (hd : ¬ p ∣ N) (hε : 0 < ε) :
    AtPrime (1/4+ε) p (normalized k f) := by
  by_cases hn : HasCM f
  · exact linear_bound hp (by positivity) (GLPrime.Registry.cm_local hf hn hp)
  exact unramified hf hn hp hd hε
omit [NeZero Q] in
lemma rescale (hf : Form N k ξ f) (hg : Form Q k χ g) (hp : p.Prime) (hd : p ∣ N)
    (hs : f p + z = g p) (hm : f p * z = χ p * (p:ℂ)^(k-1)) (j : ℕ) :
    normalized k f (p^(j+1)) = normalized k g (p^(j+1)) -
      z/((p:ℝ)^(((k:ℝ)-1)/2):ℝ) * normalized k g (p^j) := by
  rw [normalized,normalized,normalized,ramified_pow hf hp hd,← hg.split_eq hp hs hm,
    pow_succ',Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),Complex.ofReal_mul,
    div_mul_div_comm,sub_div]
theorem quarter (hf : Form N k ξ f) (hp : p.Prime) (hε : 0 < ε) :
    AtPrime (1/4+ε) p (normalized k f) := by
  by_cases hd : p ∣ N
  case neg => exact ordinary hf hp hd hε
  by_cases ha : absolute k f p ≤ 1
  · exact linear_bound hp (by positivity) (ramified_local hf hp hd ha)
  obtain ⟨M,_,ht,ψ,g,z,hg,_,hs,hm⟩ := descend_large hf hp hd (lt_of_not_ge ha)
  obtain ⟨D,hD,hh⟩ := ordinary hg hp (hp.coprime_iff_not_dvd.mp ht) hε
  let b := z/((p:ℝ)^(((k:ℝ)-1)/2):ℝ)
  refine ⟨1+(D+‖b‖*D),by positivity,fun i => ?_⟩
  cases i with
  | zero =>
    simp only [pow_zero,normalized,hf.one,Nat.cast_one,Real.one_rpow,Complex.ofReal_one,
      div_one,norm_one,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ j =>
    rw [rescale hf hg hp hd hs hm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (hh _) (mul_le_mul_of_nonneg_left ((hh j).trans
      (mul_le_mul_of_nonneg_left (monotone_power hp (by positivity) j) hD.le))
        (norm_nonneg _))).trans ?_
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
end GLPrime.Eisen.Climb
end
end

-- MeanFourth.Prime
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
def fourth (k : ℕ) (c : ℕ → ℂ) (n : ℕ) := (normalized k c n)^2
lemma fourth_mul (hf : Form N k ξ c) (i j : ℕ) (hc : i.Coprime j) :
    fourth k c (i*j) = fourth k c i * fourth k c j := by
  rw [fourth,norm_mult hf hc,mul_pow,fourth,fourth]
def masked (P k : ℕ) (c : ℕ → ℂ) (n : ℕ) :=
  if n.Coprime P then fourth k c n ^ 2 else 0
lemma masked_bound (hf : Form N k ξ c) (hr : GLPrime.Eisen.Box.regular P k c) :
    ∀ n, ‖masked P k c n‖ ≤ tau n ^ 4 := by
  refine divisor_bound ?_ ?_ ?_
  · simp [masked,fourth,normalized,hf.zero]
  · intro m n hm
    simp only [masked,Nat.coprime_mul_iff_left,fourth_mul hf m n hm]
    rw [mul_pow]
    split_ifs <;> grind
  intro p hp i
  by_cases hi : i = 0
  · simp [hi,masked,fourth,normalized,hf.one]
  rw [masked]
  split
  next hu =>
    have hc := Nat.Coprime.of_dvd_left (dvd_pow_self _ hi) hu
    rw [norm_pow,fourth,norm_pow]
    exact (pow_le_pow_left₀ (sq_nonneg _) (hr p hp hc i) 2).trans_eq (by ring)
  rw [norm_zero]
  positivity
lemma masked_weight (hf : Form N k ξ c) (hr : GLPrime.Eisen.Box.regular P k c) (hδ : 0 < δ) :
    Summable (restrict P (weight δ (fourth k c))) := by
  have hv := (divisor_summable (masked_bound hf hr)
    (show 1 < ((1+δ:ℝ):ℂ).re by simpa)).norm
  refine Summable.of_nonneg_of_le (restricted (weight_nn _ _) _) (fun n => ?_) hv
  by_cases hn : n = 0
  · simp [hn,Eisen.Climb.restrict,weight,fourth,normalized,hf.zero]
  rw [LSeries.norm_term_eq,ite_eq_right hn,Complex.ofReal_re,masked,Eisen.Climb.restrict]
  split
  · rw [norm_pow,weight]
  simp
lemma fourth_local (hf : Form N k ξ c) (hp : p.Prime) (hδ : 0 < δ) :
    Summable fun i : ℕ => weight δ (fourth k c) (p^i) := by
  obtain ⟨D,hD,hd⟩ := quarter hf hp (by positivity : 0 < δ/8)
  let g := fun n => if ∃ i : ℕ, n = p^i then fourth k c n else 0
  have hh : Growth (1/2+δ/4) g := by
    refine ⟨D^2,by positivity,fun n hn => ?_⟩
    unfold g
    split
    next he =>
      obtain ⟨i,rfl⟩ := he
      rw [fourth,norm_pow]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hd i) 2).trans_eq ?_
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity),
        show (1/4+δ/8)*((2:ℕ):ℝ) = 1/2+δ/4 by push_cast;ring]
    rw [norm_zero]
    positivity
  refine (local_weight hh (by linarith : 2*(1/2+δ/4) < 1+δ) hp).congr (fun i => ?_)
  simp only [weight,g,ite_eq_left (show ∃ j : ℕ, p^i = p^j from ⟨i,rfl⟩)]
theorem form_fourth (hf : Form N k ξ c) (hδ : 0 < δ) :
    Energy δ (fourth k c) := by
  obtain ⟨P,hP,_,_,hr⟩ := GLPrime.Eisen.Box.regular_exists hf
  exact restore (weight_nn _ _) (by simp [weight,fourth,normalized,hf.zero])
    (weight_mul _ (fourth_mul hf)) (fun _ hp => fourth_local hf hp hδ)
    hP (masked_weight hf hr hδ)
end GLPrime.Registry.AllLevel
end
end

-- MeanFourth.Vector
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
def exponent (k : ℕ) (δ : ℝ) := 4 * size k (1/4+δ/4)
def entry (k : ℕ) (δ : ℝ) (c : ℕ → ℂ) (n : ℕ) :=
  ‖c n‖^4 / (n:ℝ)^exponent k δ
lemma entry_eq (hn : 0 < n) : entry k δ c n = weight δ (fourth k c) n := by
  have h : (0:ℝ) < n := by positivity
  rw [weight,fourth,norm_pow,← pow_mul,normalized,norm_div,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),div_pow,div_div,
    ← Real.rpow_mul_natCast h.le,← Real.rpow_add h]
  unfold entry exponent size
  norm_num
  ring_nf
lemma entry_scale (v : ℂ) : entry k δ (v • c) n = ‖v‖^4 * entry k δ c n := by
  rw [entry,Pi.smul_apply,norm_smul,mul_pow,mul_div_assoc,entry]
lemma entry_add : entry k δ (c+d) n ≤ 16 * (entry k δ c n + entry k δ d n) := by
  rw [entry,entry,entry,Pi.add_apply,← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans ?_
  rcases le_total ‖c n‖ ‖d n‖ with h|h
  · refine (pow_le_pow_left₀ (by positivity) (add_le_add_left h _) 4).trans ?_
    nlinarith [show 0 ≤ ‖c n‖^4 by positivity]
  refine (pow_le_pow_left₀ (by positivity) (add_le_add_right h _) 4).trans ?_
  nlinarith [show 0 ≤ ‖d n‖^4 by positivity]
def fourthSpace (k : ℕ) (δ : ℝ) (R : ℕ → Prop) : Submodule ℂ (ℕ → ℂ) := {
  carrier := {a | ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Finset ℕ, (∀ n ∈ S, 0 < n ∧ R n) →
    ∑ n ∈ S, entry k δ a n ≤ C}
  zero_mem' := ⟨0,le_rfl,fun S _ => by simp [entry]⟩
  , add_mem' := by
    rintro c d ⟨B,hB,hc⟩ ⟨C,hC,hd⟩
    refine ⟨16*(B+C),by positivity,fun S hs => ?_⟩
    refine (sum_le_sum fun n (_ : n ∈ S) => entry_add).trans ?_
    rw [← mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (add_le_add (hc S hs) (hd S hs)) (by norm_num)
  smul_mem' := by
    rintro v c ⟨B,hB,hc⟩
    refine ⟨‖v‖^4*B,by positivity,fun S hs => ?_⟩
    simp only [entry_scale,← mul_sum]
    exact mul_le_mul_of_nonneg_left (hc S hs) (by positivity)
}
end GLPrime.Registry.AllLevel
end
end

-- MeanFourth.Units
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
lemma member_of_energy (he : Energy ε (fourth k c)) :
    c ∈ fourthSpace k ε (fun _ => True) := by
  refine ⟨_,mass_nn ε (fourth k c),fun S hs => ?_⟩
  change ∑ n ∈ S, entry k ε c n ≤ ∑' n, weight ε (fourth k c) n
  refine le_trans (le_of_eq (sum_congr rfl (fun n hn => entry_eq (hs n hn).1))) ?_
  exact (show Summable (weight ε (fourth k c)) from he).sum_le_tsum S (fun n _ => weight_nn _ _ n)
variable [NeZero M]
lemma unit_of_packet (hM : 5 ≤ M) (hk : 2 ≤ k) (V : Submodule ℂ (ℕ → ℂ))
    (he : ∀ a : Packet M k, a.seq ∈ V) : unitPart M k ≤ V := by
  have h : ⊤ ≤ V.comap (unitPart M k).subtype := by
    refine (Operators.Packet.spans hM hk).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨a,rfl⟩
    exact he a
  exact fun c hc => h (show (⟨c,hc⟩ : unitPart M k) ∈ ⊤ from trivial)
theorem unit_fourth (hM : 5 ≤ M) (hk : 2 ≤ k) (hε : 0 < ε) :
    unitPart M k ≤ fourthSpace k ε (fun _ => True) :=
  unit_of_packet hM hk _ fun a => member_of_energy (form_fourth (a.eigen.form hk) hε)
theorem initial_fourth (hM : 5 ≤ M) (hk : 2 ≤ k) (hε : 0 < ε)
    (hc : c ∈ principal M k) : c ∈ fourthSpace k ε (allowed M ∅) := by
  let d := ∑ u : (ZMod M)ˣ, cut u.val c
  have hd : d ∈ unitPart M k := Submodule.sum_mem _ fun u _ =>
    strand_unit (cut_strand hc _) u.isUnit
  obtain ⟨D,hD,hh⟩ := unit_fourth hM hk hε hd
  refine ⟨D,hD,fun S hS => ?_⟩
  refine le_trans (le_of_eq ?_) (hh S (fun n hn => ⟨(hS n hn).1,trivial⟩))
  refine Finset.sum_congr rfl fun n hn => ?_
  have ht := (hS n hn).2
  have hc' : n.Coprime M := by
    by_contra hh'
    obtain ⟨p,hp,hpn,hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh'
    exact notMem_empty _ (ht p (Nat.mem_primeFactors.mpr ⟨hp,hpm,NeZero.ne M⟩) hpn)
  have h := (ZMod.isUnit_iff_coprime n M).mpr hc'
  have he : d n = c n := by
    unfold d
    rw [Finset.sum_apply,sum_eq_single h.unit,cut,ite_eq_left h.unit_spec]
    · intro u _ hu
      exact ite_eq_right (fun he => hu (Units.ext (he.trans h.unit_spec.symm)))
    simp
  rw [entry,entry,he]
end GLPrime.Registry.AllLevel
end
end

-- MeanFourth.Radius
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
open GLPrime.Local
variable [NeZero M]
omit [NeZero M] in
lemma ramified_radius (hf : Form N k ξ c) (hp : p.Prime) (hd : p ∣ N)
    (hε : 0 < ε) : ‖c p‖ < (p:ℝ)^size k (1/4+ε) := by
  obtain ⟨D,hD,hh⟩ := quarter hf hp (by positivity : 0 < ε/2)
  have hpp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hu : 0 < (p:ℝ) := by linarith
  have ht : ‖normalized k c p‖ ≤ (p:ℝ)^(1/4+ε/2) := by
    by_contra! he
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt D ((one_lt_div (by positivity)).mpr he)
    have hg := hh i
    rw [ramified_normalized hf hp hd,norm_pow,Nat.cast_pow,← Real.rpow_natCast_mul hu.le,
      mul_comm (i:ℝ),Real.rpow_mul_natCast hu.le] at hg
    rw [div_pow,lt_div_iff₀ (by positivity)] at hi
    exact hi.not_ge hg
  have hh := ht.trans_lt <| Real.rpow_lt_rpow_of_exponent_lt hpp
    (show 1/4+ε/2 < 1/4+ε by linarith)
  rw [normalized,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_lt_iff₀ (by positivity),← Real.rpow_add hu,add_comm] at hh
  exact hh
theorem radius (hδ : 0 < δ) (hM : 5 ≤ M) (hk : 2 ≤ k)
    (hp : p.Prime) (hd : p ∣ M)
    (he : (action (by omega : 0 < k) χ ⟨p,hp⟩).HasEigenvalue μ) : ‖μ‖ < (p:ℝ)^size k (1/4+δ/4) := by
  have := neb_finite hM k χ
  have hk' : 0 < k := by omega
  obtain ⟨a,ha,hn,hv⟩ := Operators.simultaneous (commuting hk' χ)
    (Operators.eigenspace_invariant (commuting hk' χ) ⟨p,hp⟩ μ) he
  have hc := normalize a.property (fun q hq => by
    obtain ⟨z,hz⟩ := hv ⟨q,hq⟩
    exact ⟨z,congrArg Subtype.val hz⟩) (fun h => hn (Subtype.ext h))
  have he' : apply k p χ a.val = μ • a.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp ha)
  have t := congrFun he' 1
  rw [at_n,mul_one,ite_eq_right hp.not_dvd_one,add_zero,Pi.smul_apply,smul_eq_mul] at t
  have ht : a.val 1 ≠ 0 := by
    intro hh
    have h := hc.one
    simp [hh] at h
  have H := ramified_radius (hc.form hk) hp (hd.trans (dvd_pow_self _ (by decide)))
    (by positivity : 0 < δ/4)
  rw [Pi.smul_apply,smul_eq_mul,t,mul_comm μ,inv_mul_cancel_left₀ ht] at H
  exact H
end GLPrime.Registry.AllLevel
end
end

-- MeanFourth.Shrink
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.AllLevel
open OGP DM GLPrime.Eisen.Climb
open GLPrime.Line.Series (norm_mult divisor_bound divisor_summable)
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau)
open Operators (apply at_n up up_nat up_int Packet)
variable {N P k n m r j p q M : ℕ} {x y z w μ : ℂ} {a b : ℝ}
  {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} 
  {ε δ θ ρ A B C D : ℝ} {S T : Finset ℕ} {ξ : DirichletCharacter ℂ N}
lemma split_norm (hA : ‖μ‖ < A) (x y : ℂ) :
    ‖x‖^4 ≤ A^4 * ‖y‖^4 + (A/(A-‖μ‖))^4 * ‖x-μ*y‖^4 := by
  have ha := (norm_nonneg μ).trans_lt hA
  by_cases ht : ‖x‖ ≤ A*‖y‖
  · have hh := pow_le_pow_left₀ (norm_nonneg _) ht 4
    rw [mul_pow] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  have h : ‖x‖ ≤ A/(A-‖μ‖)*‖x-μ*y‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hA)]
    have hv := norm_le_norm_sub_add x (μ*y)
    rw [norm_mul] at hv
    nlinarith only [mul_le_mul_of_nonneg_left hv ha.le,
      mul_le_mul_of_nonneg_left (le_of_not_ge ht) (norm_nonneg μ)]
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 4
  rw [mul_pow] at hh
  exact hh.trans (le_add_of_nonneg_left (by positivity))
lemma shrink (c : ℕ → ℂ) (hp : p.Prime) (hμ : ‖μ‖ < (p:ℝ)^size k (1/4+δ/4)) :
    ∃ ρ C : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ C ∧
      ∀ n : ℕ, entry k δ c (p*n) ≤ ρ*entry k δ c n + C*entry k δ (thin p c - μ • c) n := by
  obtain ⟨A,ha,hA⟩ := exists_between hμ
  have ht := (norm_nonneg μ).trans_lt ha
  have hv := hp.pos
  let P := (p:ℝ)^exponent k δ
  have hP : 0 < P := by unfold P;positivity
  have hh : A^4 < P := by
    refine (pow_lt_pow_left₀ hA ht.le (by decide : (4:ℕ) ≠ 0)).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,mul_comm]
    rfl
  refine ⟨A^4/P,(A/(A-‖μ‖))^4/P,by positivity,(div_lt_one hP).mpr hh,by positivity,fun n => ?_⟩
  rw [entry,entry,entry,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)]
  refine (div_le_div_of_nonneg_right (split_norm ha (c (p*n)) (c n)) (by positivity)).trans_eq ?_
  change _ = A^4/P * _ + (A/(A-‖μ‖))^4/P * (‖c (p*n)-μ*c n‖^4 / _)
  rw [add_div,div_mul_div_comm,div_mul_div_comm]
end GLPrime.Registry.AllLevel
end
end

end Ogp01AnglesTypicalProof
