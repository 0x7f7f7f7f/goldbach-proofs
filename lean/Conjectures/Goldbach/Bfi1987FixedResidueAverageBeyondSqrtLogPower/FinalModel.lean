import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SieveSmall
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleGoal
-- SPDX-License-Identifier: Apache-2.0

/- SieveCoprime -/
/- The raw phase argument also gives uniformity after imposing
coprimality to an unrelated modulus. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

lemma RangeData.otherGroup {F : Family} {z L U N : ℕ} {C : ℝ} (r : RangeData F z L U N C)
    {q : ℕ} [NeZero q] (k : ZMod q) :
    ‖∑ n ∈ Icc L U, F.rem (cutoff z) n * character k n‖ ≤ (1/(z:ℝ)^300000000) * N := by
  have hz := r.z64
  have hz0 : 0 < (z:ℝ) := Nat.cast_pos.mpr r.zp
  have hR : 2 ≤ (z:ℝ)^400000000 := (show (2:ℝ) ≤ z by linarith).trans
    (le_self_pow₀ r.z1 (by decide))
  have hD : (z^8000000000)^2 ≤ cutoff z := by rw [cutoff,← pow_mul]
  have hT : 16*(8*((z:ℝ)^400000000)^2)^9 ≤ ((z^8000000000:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    have h₁ := Under.base (by norm_num : (0:ℝ) ≤ 16) (show (16:ℝ) ≤ z by linarith)
    have h₂ := Under.base (by norm_num : (0:ℝ) ≤ 8) (show (8:ℝ) ≤ z by linarith)
    exact ((h₁.mul ((h₂.mul ((Under.self hz0.le 400000000).pow 2)).pow 9)).mono r.z1
      (by decide : _ ≤ 8000000000)).hi
  refine (F.fourier k r.grh hD r.rough r.short hR (zero_lt_one.trans r.up) hT
    (r.test _ (by decide) le_rfl)).trans (max_le ?_ r.major_le)
  have hp : F.cost U z ((z:ℝ)^3) * (z:ℝ)^300000000 ≤ (z:ℝ)^400000000 :=
    ((r.cost.mul (Under.self hz0.le 300000000)).mono r.z1 (by decide : _ ≤ 400000000)).hi
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt r.un)
  rw [← div_le_iff₀ hn, ← div_one (F.cost U z ((z:ℝ)^3) * _)]
  exact range_absorb r.cost.lo (by positivity) (by positivity) le_rfl (by positivity) hn
    (Nat.cast_le.mpr r.un.le) hp

lemma multiples_via_group {d : ℕ} [NeZero d] (s : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ s with d ∣ n, f n) =
      (∑ k : ZMod d, ∑ n ∈ s, f n * character k n) / (d:ℂ) := by
  have hd := NeZero.pos d
  rw [sum_comm,sum_div,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  simp only [character,← mul_sum,FreeNumerator.char_orthogonal,ZMod.natCast_eq_zero_iff]
  split <;> simp [*,hd.ne']

lemma coprime_via_mob {q : ℕ} (hq : 0 < q) (s : Finset ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ s with n.Coprime q, f n) =
      ∑ d ∈ q.divisors, mob d * (∑ n ∈ s with d ∣ n, f n) := by
  simp only [mul_sum,sum_filter,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  have he : q.divisors.filter (· ∣ n) = (n.gcd q).divisors := by
    have hg := Nat.gcd_pos_of_pos_right n hq
    ext d
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hq.ne',hg.ne',and_comm]
  have hc := mob_cancel (n.gcd q)
  rw [conv] at hc
  simp only [one_mul] at hc
  rw [Nat.sum_divisorsAntidiagonal' (f:=fun _ d => mob d)] at hc
  rw [← sum_filter,he,← sum_mul,hc]
  simp [Nat.Coprime]

def unitSum (s : Finset ℕ) (q : ℕ) (f : ℕ → ℂ) := ∑ n ∈ s with n.Coprime q, f n

lemma RangeData.unit_le {F : Family} {z L U N : ℕ} {C : ℝ} (r : RangeData F z L U N C)
    {q : ℕ} (hq : 0 < q) :
    ‖unitSum (Icc L U) q (F.rem (cutoff z))‖ ≤
      q.divisors.card * ((1/(z:ℝ)^300000000) * N) := by
  rw [unitSum,coprime_via_mob hq]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  letI : NeZero d := ⟨hp.ne'⟩
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mob_le d)).trans ?_
  rw [multiples_via_group,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  exact (sum_le_sum (fun k _ => r.otherGroup (q:=d) k)).trans_eq
    (by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_comm])

end Conjectures.Goldbach.Maynard11over21.Single
end

/- SmoothHarmonic -/
/- Weighted harmonic sum in the incomplete Kloosterman estimate.
The common factor with a frequency is summed before taking the
divisor bound, including non-squarefree moduli. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset RML.ExpSum.Weil FreeNumerator Sampling.Arc
open scoped BigOperators Classical

lemma inject_sum_le {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {s : Finset ι} {t : Finset κ}
    (e : ι → κ) (ht : ∀ x ∈ s, e x ∈ t) (he : Set.InjOn e s)
    (hg : ∀ a ∈ t, 0 ≤ g a) (h : ∀ i ∈ s, f i ≤ g (e i)) :
    ∑ i ∈ s, f i ≤ ∑ a ∈ t, g a :=
  sum_le_sum_of_injOn e he (image_subset_iff.mpr ht) h (fun a ha _ => hg a ha)

namespace Smooth

variable {q : ℕ} [NeZero q]

def tariff (q i : ℕ) : ℝ := (i.gcd q:ℝ)/i

lemma tariff_sum (q : ℕ) [NeZero q] :
    ∑ i ∈ Icc 1 q, tariff q i ≤ q.divisors.card * (1+Real.log q) := by
  have hq := NeZero.pos q
  have h (i : ℕ) (_ : i ∈ Icc 1 q) : i.gcd q ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to h,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  have hv (i : ℕ) (hi : i ∈ (Icc 1 q).filter (fun j => j.gcd q = d)) : d ∣ i :=
    (mem_filter.mp hi).2 ▸ Nat.gcd_dvd_left i q
  refine le_trans ?_ (harmonic_short hq (le_refl q))
  refine inject_sum_le (·/d) ?_ ?_ (fun _ _ => by positivity) ?_
  · intro i hi
    have hm := mem_Icc.mp (mem_filter.mp hi).1
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr (by
      rw [one_mul];exact Nat.le_of_dvd hm.1 (hv i hi)), (Nat.div_le_self _ _).trans hm.2⟩
  · intro i hi j hj hij
    exact (Nat.mul_div_cancel' (hv i hi)).symm.trans
      ((congrArg (d*·) hij).trans (Nat.mul_div_cancel' (hv j hj)))
  · intro i hi
    have hm := mem_Icc.mp (mem_filter.mp hi).1
    rw [tariff,(mem_filter.mp hi).2,Nat.cast_div (hv i hi) (by positivity),inv_div]

lemma tariff_forward (q : ℕ) [NeZero q] :
    ∑ h : ZMod q, tariff q h.val ≤ q.divisors.card * (1+Real.log q) := by
  rw [← add_sum_erase _ _ (mem_univ 0)]
  simp only [ZMod.val_zero, show tariff q 0 = 0 by simp [tariff],zero_add]
  refine le_trans ?_ (tariff_sum q)
  refine inject_sum_le ZMod.val ?_ (fun _ _ _ _ he => ZMod.val_injective _ he)
    (fun _ _ => by unfold tariff; positivity) (fun _ _ => le_rfl)
  intro h hh
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero h).mpr (mem_erase.mp hh).1),
    (ZMod.val_lt h).le⟩

lemma tariff_back (q : ℕ) [NeZero q] :
    ∑ h : ZMod q, tariff q (q-h.val) ≤ q.divisors.card * (1+Real.log q) := by
  refine le_trans ?_ (tariff_sum q)
  refine inject_sum_le (fun h : ZMod q => q-h.val) ?_ ?_
    (fun _ _ => by unfold tariff; positivity) (fun _ _ => le_rfl)
  · intro h _
    exact mem_Icc.mpr ⟨Nat.sub_pos_of_lt (ZMod.val_lt h),Nat.sub_le ..⟩
  intro x _ y _ he
  apply ZMod.val_injective q
  have := ZMod.val_lt x
  have := ZMod.val_lt y
  dsimp at he
  omega

def charge (h : ZMod q) : ℝ :=
  if h = 0 then 0 else Cut.weight h * h.val.gcd q

lemma charge_le (h : ZMod q) :
    charge h ≤ tariff q h.val + tariff q (q-h.val) := by
  by_cases hh : h = 0
  · rw [charge,ite_eq_left hh]
    unfold tariff
    positivity
  rw [charge,ite_eq_right hh,Cut.weight,ite_eq_right hh,zmodFrequencyDistance,
    inv_mul_eq_div,tariff,tariff,Nat.gcd_self_sub_left (ZMod.val_lt h).le]
  rcases le_total h.val (q-h.val) with h'|h'
  · rw [min_eq_left h']
    exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h']
    exact le_add_of_nonneg_left (by positivity)

lemma charges (q : ℕ) [NeZero q] :
    ∑ h : ZMod q, charge h ≤ 2 * (q.divisors.card * (1+Real.log q)) := by
  refine (sum_le_sum (fun h _ => charge_le h)).trans ?_
  rw [sum_add_distrib,two_mul]
  exact add_le_add (tariff_forward q) (tariff_back q)

end Smooth
end Conjectures.Goldbach.Maynard11over21.Single
end

/- SmoothWeil -/
/- One completion suffices for the two unrestricted intervals.
The zero mode depends on the intervals and modulus alone. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single.Smooth
open Finset Sampling.Arc
open scoped BigOperators Classical

variable {q : ℕ} [NeZero q]

def unitsAt (q b l : ℕ) :=
  (range l).filter (fun t : ℕ => IsUnit ((t:ZMod q) + (b:ZMod q)))

def expense (q l : ℕ) : ℝ :=
  (l:ℝ)/q * q.divisors.card +
    q.divisors.card * Real.sqrt q * ((l:ℝ)/q + 2*(Real.log q + 2))

lemma expense_pos (q l : ℕ) [NeZero q] : 0 ≤ expense q l := by
  have := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast NeZero.pos q)
  unfold expense
  positivity

lemma expense_le (q l g : ℕ) [NeZero q] :
    (l:ℝ)/q * q.divisors.card * g +
    q.divisors.card * Real.sqrt ((g:ℝ)*q) * ((l:ℝ)/q + 2*(Real.log q + 2)) ≤
    g * expense q l := by
  have := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast NeZero.pos q)
  have hs : Real.sqrt g ≤ g := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by exact_mod_cast Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) g⟩
  rw [Real.sqrt_mul (by positivity)]
  unfold expense
  calc
    _ ≤ (l:ℝ)/q * q.divisors.card * g +
        q.divisors.card * ((g:ℝ) * Real.sqrt q) * ((l:ℝ)/q + 2*(Real.log q + 2)) := by gcongr
    _ = _ := by ring

def cycle (q b l : ℕ) [NeZero q] (x : ZMod q) (h : ZMod q) :=
  ∑ t ∈ unitsAt q b l, mode h (x*((t:ZMod q) + (b:ZMod q))⁻¹)

lemma mode_cycle (x h y : ZMod q) :
    SwitchSqrt.eC ((((-↑(h.val*x.val):ℤ):ℝ) * y.val)/q) = mode h (x*y) := by
  change rphase q (-↑(h.val*x.val)) y.val = _
  rw [phase_cast,mode]
  simp only [Int.cast_neg,Int.cast_natCast,Int.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val,neg_mul,mul_assoc]

lemma cycle_le (b l : ℕ) (x : (ZMod q)ˣ) (h : ZMod q) :
    ‖cycle q b l x h‖ ≤ h.val.gcd q * expense q l := by
  have hw := SwitchSqrt.incomplete_kloosterman_ap_bound q l 1 (b:ℤ)
    (-↑(h.val*(x:ZMod q).val)) 0 (Nat.coprime_one_left q)
  have hc := (ZMod.val_coe_unit_coprime x).gcd_mul_right_cancel h.val
  simp only [Nat.cast_one,one_mul,Int.cast_add,Int.cast_natCast,zero_mul,
    show SwitchSqrt.eC 0 = 1 by simp [SwitchSqrt.eC],Int.natAbs_neg,Int.natAbs_natCast,hc] at hw
  refine le_trans (le_of_eq ?_) (hw.trans (expense_le q l _))
  congr 1
  unfold cycle unitsAt
  refine sum_congr (by ext t; simp only [mem_filter]) fun t _ => ?_
  exact (mode_cycle (x:ZMod q) h ((t:ZMod q)+b)⁻¹).symm

def chargeTotal (q l : ℕ) :=
  2 * (q.divisors.card * (1+Real.log q)) * expense q l

def main (q b l c j : ℕ) [NeZero q] :=
  coef (c:ZMod q) j 0 * ((unitsAt q b l).card:ℂ)

def raw (b l c j : ℕ) (x : (ZMod q)ˣ) :=
  ∑ t ∈ unitsAt q b l, count (c:ZMod q) j (x*((t:ZMod q)+(b:ZMod q))⁻¹)

lemma raw_le (b l c j : ℕ) (x : (ZMod q)ˣ) :
    ‖raw b l c j x - main q b l c j‖ ≤ chargeTotal q l := by
  have he : raw b l c j x = ∑ h : ZMod q, coef (c:ZMod q) j h * cycle q b l x h := by
    simp only [raw,inversion,cycle,mul_sum]
    rw [sum_comm]
  have h0 : cycle q b l x 0 = ((unitsAt q b l).card:ℂ) := by simp [cycle,mode]
  rw [he,main,← h0, ← sum_erase_eq_sub (mem_univ 0)]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (charges q) (expense_pos q l))
  rw [sum_mul]
  refine (sum_le_sum (g:=fun h => charge h * expense q l) fun h hh => ?_).trans (sum_le_sum_of_subset_of_nonneg
    (erase_subset _ _) (fun h hh he => ?_))
  · have hv := (mem_erase.mp hh).1
    rw [charge,ite_eq_right hv,mul_assoc,norm_mul]
    exact mul_le_mul (coef_nonzero _ _ hv) (cycle_le _ _ _ _) (norm_nonneg _)
      (FreeNumerator.Cut.weight_pos _).le
  ·
    have heq : h = 0 := by by_contra hne;exact he (mem_erase.mpr ⟨hne,hh⟩)
    simp [heq,charge]

end Conjectures.Goldbach.Maynard11over21.Single.Smooth
end

/- SmoothResidue -/
/- Averaging the interval count over unit residues recovers precisely
the coprime contribution in apWeightC for an arbitrary fixed residue. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Sampling.Arc
open scoped BigOperators Classical

def hit (a : ℤ) (q n : ℕ) : ℂ := if (q:ℤ) ∣ (n:ℤ)-a then 1 else 0

lemma ap_eq (a : ℤ) (q n : ℕ) :
    apWeightC a q n = hit a q n - (if n.Coprime q then 1/(q.totient:ℂ) else 0) := by
  simp [apWeightC,apWeightR,hit,apply_ite Complex.ofReal]

lemma hit_eq (a : ℤ) (q n : ℕ) :
    hit a q n = if (n:ZMod q) = (a:ZMod q) then 1 else 0 := by
  simp only [hit,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,sub_eq_zero]

lemma unit_a {a : ℤ} {q : ℕ} (ha : q.Coprime a.natAbs) : IsUnit (a:ZMod q) := by
  rw [ZMod.isUnit_intCast_iff_isCoprime,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  exact ha

lemma ap_off {a : ℤ} {q n : ℕ} (ha : q.Coprime a.natAbs) (hn : ¬ n.Coprime q) :
    apWeightC a q n = 0 := by
  have he : (n:ZMod q) ≠ (a:ZMod q) := fun he => hn
    ((ZMod.isUnit_iff_coprime n q).mp (he.symm ▸ unit_a ha))
  simp [ap_eq,hit_eq,he,hn]

namespace Smooth

variable {q : ℕ} [NeZero q]

def atUnit (x : (ZMod q)ˣ) (n : ℕ) : ℂ := if (n:ZMod q) = (x:ZMod q) then 1 else 0

lemma sum_unit (n : ℕ) :
    ∑ x : (ZMod q)ˣ, atUnit x n = if n.Coprime q then 1 else 0 := by
  by_cases h : n.Coprime q
  · obtain ⟨u,e⟩ := (ZMod.isUnit_iff_coprime n q).mpr h
    rw [ite_eq_left h]
    simp [atUnit,← e,Units.val_inj]
  have hv (x : (ZMod q)ˣ) : (n:ZMod q) ≠ (x:ZMod q) := fun e =>
    h ((ZMod.isUnit_iff_coprime n q).mp (e.symm ▸ x.isUnit))
  simp [atUnit,hv,h]

lemma ap_unit {a : ℤ} {g : ℕ} (ha : q.Coprime a.natAbs) (hg : g.Coprime q) :
    ∃ x : (ZMod q)ˣ, ∀ n, apWeightC a q (g*n) =
      atUnit x n - (∑ y : (ZMod q)ˣ, atUnit y n) / q.totient := by
  obtain ⟨v,hv⟩ := unit_a ha
  have hg' := hg
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime g q).mpr hg
  refine ⟨u⁻¹*v,fun n => ?_⟩
  have he : (g:ZMod q)*n = (a:ZMod q) ↔ (n:ZMod q) = (↑(u⁻¹*v):ZMod q) := by
    rw [← hu,← hv]
    constructor
    · intro h
      rw [Units.val_mul,← h,← mul_assoc,Units.inv_mul,one_mul]
    · intro h
      rw [h,← Units.val_mul,mul_inv_cancel_left]
  rw [ap_eq,hit_eq,atUnit,sum_unit,Nat.cast_mul]
  have hiff : (g*n).Coprime q ↔ n.Coprime q := Nat.coprime_mul_iff_left.trans (and_iff_right hg')
  simp only [he,hiff,ite_div,zero_div]

lemma row_unit (c j m : ℕ) (x : (ZMod q)ˣ) :
    (∑ u ∈ range j, atUnit x (m*(u+c))) =
    if IsUnit (m:ZMod q) then count (c:ZMod q) j (x*(m:ZMod q)⁻¹) else 0 := by
  by_cases hu : IsUnit (m:ZMod q)
  · rw [ite_eq_left hu,count]
    refine sum_congr rfl fun u _ => ?_
    rw [atUnit,Nat.cast_mul,Nat.cast_add,add_comm (u:ZMod q)]
    apply if_congr _ rfl rfl
    constructor
    · intro h
      rw [← h,mul_comm (m:ZMod q),mul_assoc,ZMod.mul_inv_of_unit _ hu,mul_one]
    · intro h
      rw [h,mul_comm (m:ZMod q),mul_assoc,ZMod.inv_mul_of_unit _ hu,mul_one]
  rw [ite_eq_right hu]
  refine sum_eq_zero fun u _ => ?_
  rw [atUnit,Nat.cast_mul]
  apply ite_eq_right
  intro e
  exact hu (isUnit_of_mul_isUnit_left (show IsUnit ((m:ZMod q)*(↑(u+c:ℕ))) from e.symm ▸ x.isUnit))

lemma raw_eq (b l c j : ℕ) (x : (ZMod q)ˣ) :
    raw b l c j x = ∑ t ∈ range l, ∑ u ∈ range j, atUnit x ((t+b)*(u+c)) := by
  simp only [raw,unitsAt,sum_filter,row_unit,Nat.cast_add]
  refine sum_congr rfl fun t _ => ?_
  split_ifs <;> rfl

lemma ap_sum {a : ℤ} {g : ℕ} (ha : q.Coprime a.natAbs) (hg : g.Coprime q)
    (b l c j : ℕ) :
    ∃ x : (ZMod q)ˣ, (∑ t ∈ range l, ∑ u ∈ range j,
      apWeightC a q (g*((t+b)*(u+c)))) =
    raw b l c j x - (∑ y : (ZMod q)ˣ, raw b l c j y) / q.totient := by
  obtain ⟨x,hx⟩ := ap_unit ha hg
  refine ⟨x,?_⟩
  simp only [raw_eq,hx,sum_sub_distrib,← sum_div]
  congr 2
  rw [sum_comm (s:=univ)]
  exact sum_congr rfl fun t _ => sum_comm

lemma norm_center {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℂ} {m : ℂ} {B : ℝ}
    (h : ∀ x, ‖f x-m‖ ≤ B) (x : ι) :
    ‖f x - (∑ y, f y) / Fintype.card ι‖ ≤ 2*B := by
  have hc : 0 < Fintype.card ι := Fintype.card_pos
  have h0 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have he : f x - (∑ y, f y) / Fintype.card ι =
      f x - m - (∑ y, (f y - m)) / Fintype.card ι := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ h0]
    ring
  rw [he,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add (h x) ?_)
  rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun y _ => h y).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]))

lemma ap_le {a : ℤ} (ha : q.Coprime a.natAbs) (g b l c j : ℕ) :
    ‖∑ t ∈ range l, ∑ u ∈ range j, apWeightC a q (g*((t+b)*(u+c)))‖ ≤
    2*chargeTotal q l := by
  by_cases hg : g.Coprime q
  · obtain ⟨x,hx⟩ := ap_sum ha hg b l c j
    rw [hx,← ZMod.card_units_eq_totient q]
    exact norm_center (raw_le b l c j) x
  have he (n : ℕ) := ap_off (n:=g*n) ha (by simp [Nat.coprime_mul_iff_left,hg])
  simp only [he,sum_const_zero,norm_zero]
  have := expense_pos q l
  have := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast NeZero.pos q)
  unfold chargeTotal
  positivity

end Smooth
end Conjectures.Goldbach.Maynard11over21.Single
end

/- SmoothBox -/
/- On each interval the model expands into short divisibility
conditions. Allow unrelated cutoffs on the two sides. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

lemma unroll_Icc {A : Type*} [AddCommMonoid A] (b h : ℕ) (f : ℕ → A) :
    ∑ i ∈ Icc b h, f i = ∑ t ∈ range (h+1-b), f (t+b) := by
  symm
  refine sum_nbij' (·+b) (·-b) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    have := mem_range.mp ht
    exact mem_Icc.mpr (by omega)
  · intro t ht
    have := mem_Icc.mp ht
    exact mem_range.mpr (by omega)
  · intro i _
    omega
  · intro i hi
    have := mem_Icc.mp hi
    omega

namespace Smooth

variable {q : ℕ} [NeZero q]

lemma charge_mono (q : ℕ) [NeZero q] {l u : ℕ} (h : l ≤ u) :
    chargeTotal q l ≤ chargeTotal q u := by
  have := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast NeZero.pos q)
  unfold chargeTotal expense
  gcongr

lemma box_le {a : ℤ} (ha : q.Coprime a.natAbs) {d e L U M V : ℕ}
    (hd : 0 < d) (he : 0 < e) (hl : 0 < L) (hm : 0 < M) :
    ‖∑ m ∈ Icc L U with d ∣ m, ∑ n ∈ Icc M V with e ∣ n, apWeightC a q (m*n)‖ ≤
      2*chargeTotal q U := by
  rw [multiple_sum hd hl,unroll_Icc]
  simp_rw [multiple_sum he hm,unroll_Icc (lower M e) (V/e),
    show ∀ r s : ℕ, d*r*(e*s) = d*e*(r*s) from fun _ _ => by ring]
  refine (ap_le ha _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (charge_mono q ?_) (by norm_num))
  exact Nat.sub_le_iff_le_add.mpr (Nat.add_le_add (Nat.div_le_self U d) (Nat.le_add_left _ _))

lemma clipped_sum (l h L U : ℕ) (f g : ℕ → ℂ) :
    ∑ n ∈ Icc L U, clip l h f n * g n =
    ∑ n ∈ Icc (max L l) (min U h), f n * g n := by
  simp only [clip,ite_mul,zero_mul,← sum_filter]
  congr 1
  ext n
  simp only [mem_filter,mem_Icc,max_le_iff,le_min_iff]
  tauto

lemma model_sum (D : ℕ) {L U : ℕ} (hl : 0 < L) (g : ℕ → ℂ) :
    (∑ n ∈ Icc L U, model D n * g n) =
    ∑ d ∈ Icc 1 D, sieveC D d * ∑ n ∈ Icc L U with d ∣ n, g n := by
  rw [sum_congr rfl (fun n hn => congrArg (· * g n) (expand_model (hl.trans_le (mem_Icc.mp hn).1) D))]
  simp only [sum_mul,ite_mul,zero_mul,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]

lemma mixture (F : Family) {D L U : ℕ} {W B : ℝ} (hl : 0 < L) (g : ℕ → ℂ)
    (hw : ∀ d, ‖sieveC D d‖ ≤ W)
    (hg : ∀ l h d : ℕ, 0 < l → h ≤ U → 0 < d →
      ‖∑ n ∈ Icc l h with d ∣ n, g n‖ ≤ B) :
    ‖∑ n ∈ Icc L U, F.smooth D n * g n‖ ≤ F.normMass * (D * (W * B)) := by
  have hw0 := (norm_nonneg _).trans (hw 0)
  simp only [Family.smooth,sum_mul,mul_assoc]
  rw [sum_comm,Family.normMass,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
  rw [← mul_sum,norm_mul,clipped_sum]
  have hl' := hl.trans_le (le_max_left L (b*F.low))
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [model_sum _ hl']
  refine (norm_sum_le _ _).trans ?_
  have hc : (Icc 1 D).card = D := by simp
  refine (sum_le_card_nsmul _ _ (W*B) ?_).trans_eq (by simp [hc])
  intro d hd
  rw [norm_mul]
  exact mul_le_mul (hw d) (hg _ _ _ hl' (min_le_left ..) (mem_Icc.mp hd).1) (norm_nonneg _) hw0

end Smooth
end Conjectures.Goldbach.Maynard11over21.Single
end

/- SmoothProduct -/
/- An arbitrary product of two weights, and the estimate for the
part where both weights are clipped mixtures of divisor models. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

def form (s t : Finset ℕ) (f g K : ℕ → ℂ) :=
  ∑ m ∈ s, ∑ n ∈ t, f m * g n * K (m*n)

namespace form
variable (s t : Finset ℕ) (f g K : ℕ → ℂ)

lemma comm : form s t f g K = form t s g f K := by
  rw [form,form,sum_comm]
  exact sum_congr rfl fun n hn => sum_congr rfl fun m hm => by rw [mul_comm (f m),Nat.mul_comm]

lemma left :
    form s t f g K = ∑ m ∈ s, f m * (∑ n ∈ t, g n * K (m*n)) := by
  simp only [form,mul_sum,mul_assoc]

lemma add_left (h : ℕ → ℂ) :
    form s t (f+h) g K = form s t f g K + form s t h g K := by
  simp only [form,Pi.add_apply,add_mul,sum_add_distrib]

lemma add_right (h : ℕ → ℂ) :
    form s t f (g+h) K = form s t f g K + form s t f h K := by
  simp only [form,Pi.add_apply,mul_add,add_mul,sum_add_distrib]

lemma smul_left (c : ℂ) :
    form s t (fun n => c*f n) g K = c*form s t f g K := by
  simp only [form,mul_sum,mul_assoc]

lemma smul_right (c : ℂ) :
    form s t f (fun n => c*g n) K = c*form s t f g K := by
  rw [comm,smul_left,comm t s]

lemma disc (a : ℤ) (q : ℕ) :
    form s t f g (apWeightC a q) =
      form s t f g (hit a q) - unitSum s q f * unitSum t q g / q.totient := by
  simp only [form,ap_eq,mul_sub,sum_sub_distrib]
  congr 1
  rw [unitSum,unitSum,sum_filter,sum_filter,sum_mul,sum_div]
  refine sum_congr rfl fun m hm => ?_
  rw [mul_sum,sum_div]
  refine sum_congr rfl fun n hn => ?_
  simp only [Nat.coprime_mul_iff_left,div_eq_mul_inv]
  split_ifs <;> first | (solve | ring) | tauto

end form

lemma Family.breakup (F G : Family) (s t : Finset ℕ) (K : ℕ → ℂ) (D : ℕ) :
    form s t F.primes G.primes K =
      form s t (F.rem D) G.primes K + form t s (G.rem D) (F.smooth D) K +
        form s t (F.smooth D) (G.smooth D) K := by
  have ht (H : Family) : H.rem D + H.smooth D = H.primes := by funext n; simp [Family.rem]
  rw [form.comm t s,add_assoc,← form.add_right,ht G,← form.add_left,ht F]

lemma Smooth.pair_le {a : ℤ} {q : ℕ} [NeZero q] (ha : q.Coprime a.natAbs)
    (F G : Family) {D L U M V : ℕ} {W : ℝ} (hl : 0 < L) (hm : 0 < M)
    (hw : ∀ d, ‖sieveC D d‖ ≤ W) :
    ‖form (Icc L U) (Icc M V) (F.smooth D) (G.smooth D) (apWeightC a q)‖ ≤
      F.normMass * (D * (W * (G.normMass * (D * (W * (2*chargeTotal q U)))))) := by
  rw [form.left]
  apply mixture F hl _ hw
  intro l h d h1 h2 hd
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply mixture G hm _ hw
  intro i j e hi hj he
  rw [sum_comm]
  exact (box_le ha hd he h1 hi).trans (mul_le_mul_of_nonneg_left (charge_mono q h2) (by norm_num))

end Conjectures.Goldbach.Maynard11over21.Single
end
