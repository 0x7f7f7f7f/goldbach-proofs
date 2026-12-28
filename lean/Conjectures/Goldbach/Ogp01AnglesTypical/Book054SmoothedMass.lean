import Conjectures.Goldbach.Ogp01AnglesTypical.Book024General
import Conjectures.Goldbach.Ogp01AnglesTypical.Book030Lindelof
import Conjectures.Goldbach.Ogp01AnglesTypical.Book033Rise
import Conjectures.Goldbach.Ogp01AnglesTypical.Book039Square
import Conjectures.Goldbach.Ogp01AnglesTypical.Book040RealPoint
import Conjectures.Goldbach.Ogp01AnglesTypical.Book041UnitFlow
import Conjectures.Goldbach.Ogp01AnglesTypical.Book046Transfer
import Conjectures.Goldbach.Ogp01AnglesTypical.Book047Eich
import Conjectures.Goldbach.Ogp01AnglesTypical.Book048Eich
import Conjectures.Goldbach.Ogp01AnglesTypical.Book051BlockEnergy
import Conjectures.Goldbach.Ogp01AnglesTypical.Book053Residual
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- SmoothedMass.Table
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
def reducedTime (b : ℕ) (T : ℝ) := T-Real.log (baseQ b)
lemma sieve_absorb (p v : ℕ) (x : ℝ) :
    sieve D ψ (p*(baseQ b*v)) x = sieve D (inflated p ψ) v x := by
  apply tsum_congr
  intro n
  simp only [bead_inflated,baseQ,Nat.coprime_mul_iff_right,
    Nat.coprime_pow_right_iff (by decide : 0 < 2)]
  by_cases hb : n.Coprime b
  · by_cases hnp : n.Coprime p
    · by_cases hv : n.Coprime v
      · rw [ite_eq_left ⟨hnp,hb,hv⟩,ite_eq_left hv,ite_eq_left hnp]
      rw [ite_eq_right (fun h => hv h.2.2),ite_eq_right hv]
    simp only [hnp,false_and,ite_false,ite_self]
  have hz : bead D ψ x n = 0 := by
    rw [bead_eq,MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hb),zero_mul]
  simp [hz]
lemma at_multiple_base [NeZero b] (h : p.Coprime b) (T x : ℝ) (v : ℕ) :
    residueAt D ψ p T x (baseQ b*v) =
      (kept b p (reducedTime b T) v:ℂ)*sieve D (inflated p ψ) v x := by
  have hb : p.Coprime (baseQ b) := (h.pow_right 2).pow_right 2
  have hh : allowedModulus b p (baseQ b*v) ↔ p.Coprime v := by
    rw [allowedModulus,Nat.coprime_mul_iff_right,and_iff_right hb]
    exact and_iff_right (dvd_mul_right _ _)
  rw [residueAt,taxQ,kept,wtq_shift T baseQ_pos,reducedTime,sieve_absorb]
  by_cases hu : p.Coprime v
  · rw [ite_eq_left (hh.mpr hu),ite_eq_left hu,ofReal_mul,mul_assoc]
  rw [ite_eq_right (mt hh.mp hu),ite_eq_right hu,ofReal_zero,zero_mul,zero_mul]
lemma trace_sum [NeZero b] (h : p.Coprime b) (hp : 0 < p) (T x : ℝ) :
    HasSum (fun v => (kept b p (reducedTime b T) v:ℂ)*sieve D (inflated p ψ) v x)
      (traceAt D ψ p T x) := by
  have hh : HasSum (fun v => residueAt D ψ p T x (baseQ b*v)) (traceAt D ψ p T x) := by
    change HasSum (residueAt D ψ p T x ∘ (fun v => baseQ b*v)) _
    apply ((Quartic.Lattice.nat_inj (baseQ_pos (b:=b))).hasSum_iff _).mpr
    · exact (residueAt_sum D ψ hp T x).hasSum
    intro q hq
    have hu : ¬allowedModulus b p q := fun h => hq (by obtain ⟨v,hv⟩ := h.1;exact ⟨v,hv.symm⟩)
    simp [residueAt,taxQ,hu]
  exact hh.congr_fun fun v => (at_multiple_base D ψ h T x v).symm
lemma supply_sum (b p : ℕ) (Y : ℝ) (Z : ℂ) :
    HasSum (fun v => (kept b p Y v:ℂ) * Z) ((supply b p Y:ℂ)*Z) :=
  (Complex.hasSum_ofReal.mpr (kept_sum b p Y).hasSum).mul_right _
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Discrepancy
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
lemma kept_discrepancy [NeZero b] (hm : Covers (p*b) M) (x Y : ℝ) (v : ℕ) :
    ‖(kept b p Y v:ℂ)*sieve D (inflated p ψ) v x -
      (kept b p Y v:ℂ)*volumeAt D (inflated p ψ) x‖ ≤
    part b * (wtq Y v * ∑ d ∈ v.divisors, damage D (p*b) M x d) := by
  rcases Nat.eq_zero_or_pos v with rfl|hv
  · simp [kept,wtq]
  rw [← mul_sub,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (kept_nn _ _ _ _)]
  have hi := kept_bound (b:=b) p Y v
  refine (mul_le_mul hi (sieve_damage D (inflated p ψ) hm hv x) (norm_nonneg _)
    (mul_nonneg (wtq_nonneg _ _) part_pos.le)).trans_eq ?_
  ring
lemma trace_discrepancy [NeZero b] (hi : Select.Suitable D b) (hm : Covers b M)
    (hM : 32 ≤ M) (h : p.Coprime b) (hp : 0 < p) (T x : ℝ) :
    ‖traceAt D ψ p T x - (supply b p (reducedTime b T):ℂ) * volumeAt D (inflated p ψ) x‖ ≤
      part b * (wtCost * Real.exp (reducedTime b T) * debit D (p*b) M x) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have h₁ : Covers (p*b) M := fun d hd hv => dvd_mul_of_dvd_right (hm d hd hv) p
  obtain ⟨C,hC⟩ := bounded_gaussian D (hi.enlarged D (dvd_mul_left b p))
  have ha := (trace_sum D ψ h hp T x).sub
    (supply_sum b p (reducedTime b T) (volumeAt D (inflated p ψ) x))
  refine le_of_tendsto ha.norm (.of_forall fun S => ?_)
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (s:=S) fun v _ => kept_discrepancy D ψ h₁ x (reducedTime b T) v).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (divisor_weight _ S _ (damage_nn _ _ _ _)
    (damage_sum D hC hM x)) part_pos.le
lemma supply_nn (b p : ℕ) (Y : ℝ) : 0 ≤ supply b p Y :=
  tsum_nonneg (kept_nn b p Y)
lemma supply_le [NeZero b] (p : ℕ) (Y : ℝ) :
    supply b p Y ≤ part b * (wtCost*Real.exp Y) := by
  apply ((kept_sum b p Y).tsum_le_tsum (kept_bound p Y) ((wtq_sum Y).mul_right (part b))).trans
  rw [tsum_mul_right,mul_comm]
  exact mul_le_mul_of_nonneg_left (window_sum_le _) part_pos.le
lemma trace_approx [NeZero b] (hi : Select.Suitable D b) (hm : Covers b M)
    (hM : 32 ≤ M) (h : p.Coprime b) (hp : 0 < p) (T x : ℝ) :
    ‖traceAt D ψ p T x - (supply b p (reducedTime b T):ℂ) * limitAt D (inflated p ψ)‖ ≤
      part b * (wtCost * Real.exp (reducedTime b T)) *
        (debit D (p*b) M x + ‖volumeAt D (inflated p ψ) x - limitAt D (inflated p ψ)‖) := by
  rw [mul_add]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((supply b p (reducedTime b T):ℂ)*volumeAt D (inflated p ψ) x) _).trans (add_le_add ?_ ?_)
  · rw [mul_assoc]
    exact trace_discrepancy D ψ hi hm hM h hp T x
  rw [← mul_sub,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (supply_nn _ _ _)]
  exact mul_le_mul_of_nonneg_right (supply_le p _) (norm_nonneg _)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Gap
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
variable {δ α : ℝ}
def Enough (M : ℕ) (α δ : ℝ) := 32 * wtCost * shortage M < α/2*δ
lemma enough_large (ha : 0 < α) (hd : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, Enough M α δ := by
  have hh := shortage_small.const_mul (32*wtCost)
  rw [mul_zero] at hh
  exact hh.eventually (gt_mem_nhds (show 0 < α/2*δ by positivity))
lemma debit_small [NeZero b] (hi : Select.Suitable D b) (hM : 32 ≤ M)
    (ha : 0 < α) (hh : Enough M α δ) (hc : Lower D b ψ δ) :
    ∀ᶠ x in atTop, wtCost * (debit D b M x + ‖volumeAt D ψ x - limitAt D ψ‖)
      ≤ α/2 * ‖limitAt D ψ‖ := by
  have ht := ((debit_tends D hi hM).add
    ((volume_limit D ψ hi).sub_const (limitAt D ψ)).norm).const_mul wtCost
  rw [sub_self,norm_zero,add_zero] at ht
  have hl : wtCost * lateDebit D b M < α/2 * ‖limitAt D ψ‖ := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (lateDebit_bound D hi hM) wtCost_pos.le)
    unfold Lower at hc
    unfold Enough at hh
    have hv := mul_lt_mul_of_pos_right hh (pos_limit_pos D hi)
    have hz := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ α/2)
    linarith only [hv,hz]
  exact (ht.eventually (gt_mem_nhds hl)).mono fun _ h => h.le
lemma limit_pos [NeZero b] (hi : Select.Suitable D b)
    (hd : 0 < δ) (hc : Lower D b ψ δ) : 0 < ‖limitAt D ψ‖ :=
  lt_of_lt_of_le (mul_pos hd (pos_limit_pos D hi)) hc
def Gain (b p : ℕ) (α : ℝ) :=
  ∀ Y : ℝ, 2 ≤ Real.exp Y → part b * α * Real.exp Y ≤ supply b p Y
def ratioCost (b : ℕ) (α Y : ℝ) (Z : ℂ) := part b * α * Real.exp Y * ‖Z‖
theorem trace_short [NeZero b] (hi : Select.Suitable D b) (hm : Covers b M)
    (hM : 32 ≤ M) (h : p.Coprime b) (hp : 0 < p)
    (ha : 0 < α) (hh : Enough M α δ) (hc : Lower D b ψ δ) :
    ∀ᶠ x : ℝ in atTop, ∀ T : ℝ,
      ‖traceAt D ψ p T x - (supply b p (reducedTime b T):ℂ) * limitAt D (inflated p ψ)‖ ≤
        ratioCost b α (reducedTime b T) (limitAt D (inflated p ψ)) / 2 := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have hi' := hi.enlarged D (dvd_mul_left b p)
  have hg := lower_enlarged D ψ hi p hc
  filter_upwards [debit_small D (inflated p ψ) hi' hM ha hh hg] with x hx T
  apply (trace_approx D ψ hi hm hM h hp T x).trans
  have ht := mul_le_mul_of_nonneg_left hx
    (mul_nonneg (part_pos (b:=b)).le (Real.exp_pos (reducedTime b T)).le)
  unfold ratioCost
  exact le_trans (le_of_eq (by ring)) (ht.trans_eq (by ring))
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Integrated
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
variable {δ α : ℝ}
lemma collect_lower {f : ℝ → ℂ} (hf : Continuous f) (hT : 0 ≤ T)
    (hZ : R ≤ ‖Z‖) (he : ∀ x ∈ arc T (T/10), ‖f x - Z‖ ≤ R / 2) :
    T / 10 * R ≤ ‖collect T (T/10) f‖ := by
  have h := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=arc T (T/10)) measure_Icc_lt_top he
  rw [integral_sub (μ:=volume.restrict (arc T (T/10))) (f:=f) (g:=fun _ => Z)
    hf.integrableOn_Icc continuous_const.integrableOn_Icc, setIntegral_const,
    arc_volume T (by positivity : 0 ≤ T/10)] at h
  rw [norm_sub_rev] at h
  have hl := (norm_sub_norm_le _ _).trans h
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (T/10))] at hl
  unfold collect
  linarith only [hl,mul_le_mul_of_nonneg_left hZ hT]
theorem integrated_lower [NeZero b] (hi : Select.Suitable D b) (hm : Covers b M)
    (hM : 32 ≤ M) (h : p.Coprime b) (hp : 0 < p)
    (ha : 0 < α) (hh : Enough M α δ) (hc : Lower D b ψ δ) (hs : Gain b p α) :
    ∀ᶠ T : ℝ in atTop, T / 10 * ratioCost b α (reducedTime b T) (limitAt D (inflated p ψ))
      ≤ ‖centerTrace D ψ p 0 T‖ := by
  obtain ⟨B,hg⟩ := bounded_gaussian D hi
  obtain ⟨X,hX⟩ := eventually_atTop.1 (trace_short D ψ hi hm hM h hp ha hh hc)
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop X,
    eventually_ge_atTop (Real.log 2 + Real.log (baseQ b))] with T hT ht hY
  have hs' := hs (reducedTime b T)
    ((Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp (by unfold reducedTime; linarith))
  simp only [centerTrace,add_zero]
  apply collect_lower (Z:=(supply b p (reducedTime b T):ℂ) * limitAt D (inflated p ψ))
    (trace_cont ψ hg p T) hT
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (supply_nn _ _ _)]
    exact mul_le_mul_of_nonneg_right hs' (norm_nonneg _)
  · intro x hx
    have hi' := hx.1
    unfold center at hi'
    exact hX x (by linarith) T
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Survival
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
variable {δ α : ℝ}
theorem survival [NeZero b] (hi : Select.Suitable D b) (hm : Covers b M)
    (hM : 32 ≤ M) (h : p.Coprime b) (hp : 0 < p)
    (ha : 0 < α) (hd : 0 < δ) (hh : Enough M α δ) (hc : Lower D b ψ δ) (hs : Gain b p α) :
    ¬ Near (centerTrace D ψ p 0) (fun _ => 0) := by
  rintro ⟨C,hC,hc'⟩
  let _ : NeZero p := ⟨hp.ne'⟩
  let Z := limitAt D (inflated p ψ)
  let A := part b * α * ‖Z‖ / (10 * baseQ b)
  have hZ : 0 < ‖Z‖ := limit_pos D (inflated p ψ) (hi.enlarged D (dvd_mul_left b p))
    hd (lower_enlarged D ψ hi p hc)
  have hq : 0 < (baseQ b : ℝ) := by exact_mod_cast (baseQ_pos (b:=b))
  have hφ := part_pos (b:=b)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨T,ht,hT,hg⟩ := ((integrated_lower D ψ hi hm hM h hp ha hh hc hs).and
    ((eventually_ge_atTop (0:ℝ)).and (eventually_gt_atTop (C/A)))).exists
  have hu := hc' T hT
  simp only [sub_zero] at hu
  have ho : T/10 * ratioCost b α (reducedTime b T) Z = T*A * Real.exp T := by
    rw [ratioCost,reducedTime,Real.exp_sub,Real.exp_log hq]
    unfold A
    field_simp
  apply ((mul_lt_mul_of_pos_right ((div_lt_iff₀ hA).mp hg) (Real.exp_pos T)).not_ge)
  exact ho.symm.le.trans (ht.trans hu)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- SmoothedMass.Support
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable {S : Finset ℕ} {M : ℕ}
open GLPrime.Line.Series (inflated)
open Residual (smooth_ne smooth_unit)
variable {Z : ℂ}
variable {δ α : ℝ}
theorem supported [NeZero b] (hi : Select.Suitable D b)
    (hz : Square.regular D ψ 1 ≠ 0) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ψ p ≠ 1 → coeff D p = 0 := by
  obtain ⟨δ,hd,hl⟩ := lower_exists D ψ hi hz
  obtain ⟨α,ha,had⟩ := adequate
  obtain ⟨M,hm,hM,hh⟩ := (had.and ((eventually_ge_atTop 32).and (enough_large ha hd))).exists
  let r := M.factorial
  let _ : NeZero r := ⟨(Nat.factorial_pos M).ne'⟩
  have hcov : Covers (r*b) M := fun d h hd' =>
    dvd_mul_of_dvd_left (Nat.dvd_factorial h hd') b
  have hi' := hi.enlarged D (dvd_mul_left b r)
  have hc : (inflated r ψ)^3 = 1 := by
    unfold inflated
    rw [← map_pow,Outer.cubic D ψ hi hz,map_one]
  have hl' := lower_enlarged D ψ hi r hl
  filter_upwards [eventually_gt_atTop (r*b),eventually_ge_atTop M] with p ht hpM hp' hn
  have h := hp'.coprime_iff_not_dvd.mpr
    fun h => ht.not_ge (Nat.le_of_dvd (NeZero.pos (r*b)) h)
  have hL : ¬ p ∣ D.L := fun hd' => hp'.coprime_iff_not_dvd.mp h (hd'.trans (hi'.level D))
  have hn' : inflated r ψ p ≠ 1 := fun h₀ =>
    hn ((GLPrime.Line.Series.base_unit h ψ).symm.trans h₀)
  by_contra he
  exact survival D (inflated r ψ) hi' hcov hM h hp'.pos ha hd hh hl' (hm hcov p hpM hp')
    (vanishing D (inflated r ψ) hi' hc h hL hp' hn' he)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Coeff.EvenPole
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Coeff
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
variable {A B : (Subalgebra ℚ ℂ)} {F G H : (PowerSeries ℂ)} {U V : Polynomial (PowerSeries ℂ)}
open OGP (Form wt)
variable {ξ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
open GLPrime.Eisen.Quartic
variable {ψ : DirichletCharacter ℂ q} {D : Datum}
lemma principal_of_late [NeZero q] (h : ∀ᶠ p : ℕ in atTop, p.Prime → ψ p = 1) : ψ = 1 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  apply MulChar.ext
  intro u
  let m := (u.val : ZMod q).val
  have hm : (m : ZMod q) = u := ZMod.natCast_zmod_val _
  have hc := (ZMod.isUnit_iff_coprime m q).mp (hm.symm ▸ u.isUnit)
  obtain ⟨p,hp,h,hc'⟩ := Nat.forall_exists_prime_gt_and_modEq M (NeZero.ne q) hc
  have he := (ZMod.natCast_eq_natCast_iff _ _ q).mpr hc'
  rw [MulChar.one_apply u.isUnit,← hm,← he,hM p hp.le h]
lemma zero_iff (D : Datum) (hp : p.Prime) :
    Quartic.coeff D p = 0 ↔ wt D.k D.c p = 1 := by
  rw [Quartic.coeff_eq,Periodic.A_prime _ _ D.form hp,Periodic.a₁,Adjoint.weights,sub_eq_zero]
  exact_mod_cast Iff.rfl
theorem even_no_residue [NeZero q] (hi : Select.Suitable D q) (hk : Even D.k) (hn : ψ ≠ 1) :
    Square.regular D ψ 1 = 0 := by
  by_contra h
  apply hn
  apply principal_of_late
  filter_upwards [DiagonalMean.supported D ψ hi h,even_weight D.form hk] with p hg he hp
  by_contra hne
  exact he hp ((zero_iff D hp).mp (hg hp hne))
end GLPrime.Eisen.Coeff
end
end

-- Eich.Exceptional
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {d ℓ : ℕ}
variable {H L : Subgroup GQ} {P₀ : ℕ} {a : ℕ → ℂ}
open OGP (Form wt)
variable {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
def Exceptional (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) :=
  ∃ (c : GQ) (H L : Subgroup GQ) (P₀ : ℕ), IsComplexConj c ∧ Cubic H c ∧
    QuotientData H c L ∧ Entries H L P₀ a (fun p => χ p * (p:ℂ)^(k-1))
theorem exceptional (hf : Form N k χ a) (hk : Odd k) (h : ψ^3 = 1) (hn : ψ ≠ 1)
    (hs : ∀ᶠ p : ℕ in atTop, p.Prime → ψ p ≠ 1 → wt k a p = 1) : Exceptional N k χ a := by
  obtain ⟨P₀,hP⟩ := eventually_atTop.mp hs
  obtain ⟨c,hc⟩ := exists_conj
  have hH := cubic h hn hc
  obtain ⟨L,P',hL,he⟩ := form_quotient (P₀:=max (q+1) P₀) hf hk hc hH (by
    intro p hp hp' g hg hg'
    refine hP _ (le_of_max_le_right hp) hp'.out (fun hu => hg' ?_)
    change galoisChar ψ g = 1
    apply Units.ext
    have hq := hp'.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (NeZero.pos q) (le_of_max_le_left hp))
    rw [galoisChar_apply,cycl_frob hg hq,hu,Units.val_one])
  exact ⟨c,_,L,P',hc,hH,hL,he⟩
open GLPrime.Eisen GLPrime.Eisen.Quartic
theorem exceptional_of_residue {D₀ : Datum} (hi : Select.Suitable D₀ q) (hk : Odd D₀.k)
    (h : ψ^3 = 1) (hn : ψ ≠ 1) (hr : Square.regular D₀ ψ 1 ≠ 0) :
    Exceptional D₀.L D₀.k D₀.ξ D₀.c := by
  apply exceptional D₀.form hk h hn
  filter_upwards [DiagonalMean.supported D₀ ψ hi hr] with p hp h' he
  exact (Coeff.zero_iff _ h').mp (hp h' he)
end GLPrime.Eich
end
end

-- QuarticField.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
open OGP (Form wt)
variable {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {P : ℕ}
  {B : Type} [CommRing B] {t : ℂ}
lemma weight_square (hf : Form N k χ a) (hd : p.Coprime N) :
    a p ^ 2 = (wt k a p : ℂ) * (χ p * (p:ℂ)^(k-1)) := by
  have he : (wt k a p : ℂ) * (p:ℂ)^(k-1) = a p * conj (a p) := by
    rw [OGP.wt_eq hf.weight,Complex.mul_conj,← Complex.sq_norm]
    push_cast
    exact div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast NeZero.ne p))
  rw [mul_left_comm,he]
  linear_combination a p * OGP.Model.self_dual hf Fact.out hd
lemma weight_pattern (hf : Form N k χ a) (hd : p.Coprime N)
    (he : Entries H L P a (fun p => χ p * (p:ℂ)^(k-1))) (hp : P ≤ p) :
    Pattern H L p (wt k a p) := by
  intro g hg
  have hb : χ p * (p:ℂ)^(k-1) ≠ 0 := mul_ne_zero
    ((ZMod.unitOfCoprime p hd).isUnit.map χ).ne_zero
    (pow_ne_zero _ (by exact_mod_cast NeZero.ne p))
  apply mul_right_cancel₀ hb
  rw [← weight_square hf hd]
  have ht := he p hp g hg
  unfold CubicTrace.prescribes at ht
  rw [ht]
  split_ifs <;> simp
lemma Shape.den (hs : Shape K p t) (h : ∑ u : Point K p, u.degree = 4)
    (f : ℂ →+* B) (z : B) :
    localDen K p z = (1-z)^2*((1+z)^2 - f t*z) := by
  cases hs with
  | split he =>
    rw [local_uniform h one_pos (l:=4) rfl he,map_ofNat]
    ring
  | pair he =>
    rw [local_uniform h (by decide : 0 < 2) (l:=2) rfl he,map_zero]
    ring
  | cycle he =>
    obtain ⟨u,hu⟩ := he
    rw [local_three h u hu,map_one]
    ring
end GLPrime.QuarticField
end
end

-- QuarticField.Field
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
open OGP (Form wt)
variable {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {P : ℕ}
  {B : Type} [CommRing B] {t : ℂ}
structure Matches (K : Type) [Field K] [NumberField K] (k : ℕ) (a : ℕ → ℂ) : Prop where
  rank : Module.finrank ℚ K = 4
  imaginary : IsTotallyComplex K
  shapes : ∀ᶠ p : ℕ in atTop, p.Prime → Shape K p (wt k a p)
theorem of_exceptional (hf : Form N k χ a) (h : Eich.Exceptional N k χ a) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Matches K k a := by
  obtain ⟨c,H,L,P,hc,hH,hL,he⟩ := h
  obtain ⟨J,hj⟩ := exists_cover hH hL
  have : Fact (IsOpen (J : Set GQ)) := ⟨hj.conductor⟩
  have : J.FiniteIndex := ⟨hj.index.trans_ne (by decide)⟩
  refine ⟨fixed J,inferInstance,inferInstance,fixed_rank hj,fixed_complex hj hc,?_⟩
  filter_upwards [(fixed_subgroup J).detect,eventually_ge_atTop P,eventually_gt_atTop N]
    with p hd hp hn hp'
  let _ : Fact p.Prime := ⟨hp'⟩
  exact hj.shape (hd hp') (weight_pattern hf
    (hp'.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf.level hn)) he hp)
open GLPrime.Eisen.RealTwist PowerSeries
theorem Matches.local_factors (h : Matches K k a) (hf : Form N k χ a) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      atPrime p (basic hf) * localDen K p (X : PowerSeries ℂ) = 1 := by
  filter_upwards [h.shapes,eventually_gt_atTop (discr K).natAbs,eventually_gt_atTop N]
    with p hs hd hn hp
  rw [at_basic hf hp.out (Nat.not_dvd_of_pos_of_lt hf.level hn),
    (hs hp.out).den ((Point.sum_degree hd).trans h.rank) C]
  simpa only [wt,HolShift.absolute,Complex.ofReal_pow,quadratic] using
    localR_mul (HolShift.absolute k a p)
end GLPrime.QuarticField
end
end

-- QuarticField.Evaluation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open PowerSeries
variable {F G : PowerSeries ℂ} {z w v : ℂ}
def Value (F : PowerSeries ℂ) (z w : ℂ) :=
  HasSum (fun n => coeff n F * z^n) w
namespace Value
lemma mul (hf : Value F z w) (hg : Value G z v) : Value (F*G) z (w*v) := by
  unfold Value at *
  have hs := summable_sum_mul_antidiagonal_of_summable_norm' hf.summable.norm hf.summable
    hg.summable.norm hg.summable
  rw [← hf.tsum_eq,← hg.tsum_eq,tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    hf.summable.norm hg.summable.norm]
  refine hs.hasSum.congr_fun fun n => ?_
  rw [PowerSeries.coeff_mul,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mem_antidiagonal.mp hi,pow_add]
  ring
lemma sub (hf : Value F z w) (hg : Value G z v) : Value (F-G) z (w-v) := by
  unfold Value at *
  apply (hf.sub hg).congr_fun
  intro n
  rw [map_sub,sub_mul]
lemma X_pow (z : ℂ) (n : ℕ) : Value (X^n) z (z^n) := by
  apply (hasSum_ite_eq' n (z^n)).congr_fun
  intro i
  by_cases he : i = n
  · simp [he,coeff_X_pow]
  simp [he,Ne.symm he,coeff_X_pow]
lemma one (z : ℂ) : Value 1 z 1 := by simpa using X_pow z 0
lemma product {ι : Type} {f : ι → PowerSeries ℂ} {g : ι → ℂ} (s : Finset ι)
    (h : ∀ i, Value (f i) z (g i)) : Value (∏ i ∈ s, f i) z (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using one z
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi]; exact (h i).mul ih
end Value
end GLPrime.QuarticField
end
end

-- QuarticField.Current
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
variable [Fact p.Prime]
open OGP (Form wt)
variable {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {P : ℕ}
  {B : Type} [CommRing B] {t : ℂ}
open GLPrime.Eisen.RealTwist GLPrime.Eisen.Rankin
open PowerSeries
variable {q : ℕ} {s : ℂ} {σ : ℝ} {f : ArithmeticFunction ℂ}
omit [Fact p.Prime] in
lemma tower_power (p m : ℕ) (s : ℂ) :
    (↑(p^m:ℕ):ℂ)^s = ((p:ℂ)^s)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ p,Nat.cast_mul,Complex.natCast_mul_natCast_cpow,ih,pow_succ]
def current (f : ArithmeticFunction ℂ) (p : ℕ) (s : ℂ) :=
  ∑' j : ℕ, LSeries.term f s (p^j)
lemma current_value (hf : LSeriesSummable f s) :
    Value (atPrime p f) ((p:ℂ)^(-s)) (current f p s) := by
  have hi : Function.Injective (fun j : ℕ => p^j) :=
    Nat.pow_right_injective (Fact.out : p.Prime).one_lt
  apply (hf.comp_injective hi).hasSum.congr_fun
  intro j
  rw [Function.comp_apply,LSeries.term_of_ne_zero (pow_ne_zero _ (NeZero.ne p)),
    div_eq_mul_inv,← Complex.cpow_neg,tower_power,atPrime,coeff_mk]
lemma eval_den (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (z : ℂ) :
    Value (localDen K p (X:PowerSeries ℂ)) z (localDen K p z) :=
  Value.product _ (fun u => (Value.one z).sub (Value.X_pow z u.degree))
lemma current_inv (hf : LSeriesSummable f s)
    (he : atPrime p f * localDen K p (X:PowerSeries ℂ) = 1) :
    current f p s = (localDen K p ((p:ℂ)^(-s)))⁻¹ := by
  have ht := (current_value (p:=p) hf).mul (eval_den K p _)
  rw [he] at ht
  exact eq_inv_of_mul_eq_one_left (HasSum.unique ht (Value.one _))
omit [Fact p.Prime] in
lemma hasProd_current (hm : f.IsMultiplicative) (hf : LSeriesSummable f s) :
    HasProd (fun p : Nat.Primes => current f p.val s) (LSeries f s) := by
  have h₁ : LSeries.term f s 1 = 1 := by simp [hm.map_one]
  have he {m n : ℕ} (h : m.Coprime n) :
      LSeries.term f s (m*n) = LSeries.term f s m * LSeries.term f s n := by
    simp only [LSeries.term_def₀ (show f 0 = 0 from ArithmeticFunction.map_zero),hm.map_mul_of_coprime h,
      Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
    ring
  exact EulerProduct.eulerProduct_hasProd h₁ he hf.norm (LSeries.term_zero _ _)
end GLPrime.QuarticField
end
end

-- QuarticField.Partition
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
local instance nat_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
def project (K : Type) [Field K] (t : Σ p : Nat.Primes, Point K p.val) : FinPlace K := t.2.v
lemma project_inj (K : Type) [Field K] [NumberField K] : Function.Injective (project K) := by
  rintro ⟨p,⟨v,hv⟩⟩ ⟨q,⟨w,hw⟩⟩ (h : v = w)
  subst w
  have he : p = q := Subtype.ext (Nat.dvd_antisymm
    ((v.natCast_mem_iff_dvd hv).mp hw) ((v.natCast_mem_iff_dvd hw).mp hv))
  subst p
  rfl
lemma project_onto (K : Type) [Field K] [NumberField K] : Function.Surjective (project K) := by
  intro v
  have : v.asIdeal.IsMaximal := v.isMaximal
  let p := ringChar (𝓞 K ⧸ v.asIdeal)
  have hp : p.Prime := CharP.prime_ringChar _
  have hm : (p:𝓞 K) ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_natCast,ringChar.spec]
  exact ⟨⟨⟨p,hp⟩,v,hm⟩,rfl⟩
def partition (K : Type) [Field K] [NumberField K] :
    (Σ p : Nat.Primes, Point K p.val) ≃ FinPlace K :=
  Equiv.ofBijective _ ⟨project_inj K,project_onto K⟩
lemma partition_norm (K : Type) [Field K] [NumberField K] (p : Nat.Primes)
    (u : Point K p.val) : (partition K ⟨p,u⟩).q = p.val ^ u.degree := u.norm
end GLPrime.QuarticField
end
end

-- QuarticField.Zeta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
local instance natFactZeta (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {σ : ℝ} {s : ℂ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {q : ℕ}
open OGP (Form wt)
def zetaReal (K : Type) [Field K] [NumberField K] (σ : ℝ) :=
  eulerProd (fun _ : FinPlace K => 1) σ
def den (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (s : ℂ) :=
  localDen K p.val ((p.val:ℂ)^(-s))
lemma zeta_product (K : Type) [Field K] [NumberField K] (hs : 1 < σ) :
    HasProd (fun p : Nat.Primes => (den K p σ)⁻¹) (zetaReal K σ) := by
  have he := hasProd_eulerProd (a:=fun _ : FinPlace K => 1) (by simp) hs
  refine HasProd.sigma ((partition K).hasProd_iff.mpr he) (fun p => ?_)
  convert hasProd_fintype (fun u : Point K p.val =>
    (1 - (1:ℂ) * ((partition K ⟨p,u⟩).q:ℂ)^(-(σ:ℂ)))⁻¹) using 1
  · rfl
  simp only [partition_norm,tower_power,one_mul,prod_inv_distrib,den,localDen]
lemma zeta_series (K : Type) [Field K] [NumberField K] (hs : 1 < σ) :
    HasSum (fun I : Ideal (𝓞 K) => (I.absNorm:ℂ)^(-(σ:ℂ))) (zetaReal K σ) := by
  simpa only [MonoidHom.one_apply,one_mul,zetaReal] using
    hasSum_eulerProd (1 : Ideal (𝓞 K) →* ℂ) (by simp) hs
lemma den_ne (K : Type) [Field K] [NumberField K] (p : Nat.Primes) (hs : 1 < σ) :
    den K p σ ≠ 0 := by
  unfold den localDen
  apply prod_ne_zero_iff.mpr
  intro u _
  rw [← tower_power,← u.norm]
  refine sub_ne_zero.mpr (Ne.symm ?_)
  apply ne_of_apply_ne norm
  rw [norm_one,Complex.norm_natCast_cpow_of_pos u.v.q_pos,Complex.neg_re,Complex.ofReal_re]
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast u.v.one_lt_q) (by linarith)).ne
end GLPrime.QuarticField
end
end

-- Quartet.Reassemble
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
open GLPrime.QuarticField Complex
omit [IsTotallyComplex K]
lemma nonzero_ideal_sum (K : Type) [Field K] [NumberField K] (hs : 1 < s) :
    HasSum (fun i : (Ideal (𝓞 K))⁰ => (i.val.absNorm:ℂ)^(-(s:ℂ))) (zetaReal K s) := by
  have hu : Function.support (fun I : Ideal (𝓞 K) => (I.absNorm:ℂ)^(-(s:ℂ))) ⊆
      (nonZeroDivisors (Ideal (𝓞 K)) : Set (Ideal (𝓞 K))) := by
    intro I hI
    apply mem_nonZeroDivisors_of_ne_zero
    rintro rfl
    change (Ideal.absNorm (0 : Ideal (𝓞 K)) : ℂ) ^ (-(s:ℂ)) ≠ 0 at hI
    have hn : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    exact hI (by rw [map_zero,Nat.cast_zero,zero_cpow (neg_ne_zero.mpr hn)])
  exact (hasSum_subtype_iff_of_support_subset hu).mpr (zeta_series K hs)
lemma class_sum (hs : 1 < s) (f : ClassGroup (𝓞 K) → ℂ)
    (h : ∀ C, HasSum (fun i : ClassFiber C => (i.val.val.absNorm:ℂ)^(-(s:ℂ))) (f C)) :
    ∑ C, f C = zetaReal K s := by
  have h₀ := nonzero_ideal_sum K hs
  have hh := (Equiv.sigmaFiberEquiv (ClassGroup.mk0 (R:=𝓞 K))).hasSum_iff.mpr h₀
  exact (hasSum_fintype f).unique (HasSum.sigma hh h)
end GLPrime.Four
end
end

-- Quartet.Complete
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Four
open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace FourierTransform
variable {i : Fin 4} {a b c r t s R : ℝ} {w z : ℂ}
variable {B D : Frame} {m n : Z} {u v : Plane} {x y : X}
open Real (exp sqrt)
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
open GLPrime.QuarticField
def PositiveSeries (D : ℝ → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (w : ι → ℝ) (c : ℝ), 0 < c ∧ (∀ i, 0 < w i) ∧
    ∀ s : ℝ, 1 < s → HasSum (fun i => (c:ℂ) * (w i : ℂ)^(-(s:ℂ))) (D s)
theorem complete (h : Module.finrank ℚ K = 4) :
    ∃ (F : ℂ → ℂ) (G : ClassGroup (𝓞 K) → ℝ → ℂ),
      Regular F ∧ (∀ C, PositiveSeries (G C)) ∧
      ∀ s : ℝ, 1 < s → F s = (fullGamma s:ℂ) * zetaReal K s ∧
        F (1-s) = (fullGamma s:ℂ) * ∑ C, G C s := by
  obtain ⟨e⟩ := has_places h
  have hr := class_reflection e
  unfold Reflects at hr
  choose P ι hι w c hP hc hw hp hd using hr
  refine ⟨fun z => ∑ C, P C z,fun C s => P C (1-s)/fullGamma s,?_,
    fun C => ⟨ι C,hι C,w C,c C,hc C,hw C,hd C⟩,fun s hs => ?_⟩
  · intro z hz hz'
    exact DifferentiableAt.fun_sum (fun C _ => hP C z hz hz')
  · have hn := Complex.ofReal_ne_zero.mpr (gamma_pos (show 0 < s by linarith)).ne'
    have hu : (∑ C, P C s / fullGamma s) = zetaReal K s := by
      refine class_sum hs _ (fun C => ?_)
      simpa only [Complex.ofReal_natCast] using hp C s hs
    constructor
    · rw [← hu,← sum_div,mul_div_cancel₀ _ hn]
    · rw [← sum_div,mul_div_cancel₀ _ hn]
end GLPrime.Four
end
end

-- DirichletRay.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DirichletRay
open Complex
variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {a : ι → ℂ} {x y s t B : ℝ}
  {z : ℂ} {F G : ℝ → ℂ}
open GLPrime.Four
variable {c : ℝ}
lemma finite_bases (hc : 0 < c) (hw : ∀ i, 0 < w i)
    (h : Summable (fun i => (c:ℂ) * (w i : ℂ)^(-(2:ℂ)))) :
    Bases w := by
  refine ⟨hw,fun x => ?_⟩
  let y := |x|+1
  have hy : 0 < y := by unfold y; positivity
  have he : 0 < c * (y^2)⁻¹ := by positivity
  have hf : {i | ¬ ‖(c:ℂ) * (w i : ℂ)^(-(2:ℂ))‖ < c * (y^2)⁻¹}.Finite :=
    h.norm.tendsto_cofinite_zero.eventually (gt_mem_nhds he)
  refine hf.subset fun i hi => not_lt.mpr ?_
  have hi' : w i ≤ y := le_trans hi ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc,cpow_neg,cpow_ofNat,norm_inv,
    norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hw _)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos (hw i))
    (pow_le_pow_left₀ (hw i).le hi' 2)) hc.le
lemma positive_expansion (h : PositiveSeries F) : Expansion F := by
  obtain ⟨ι,_,w,c,hc,hw,h⟩ := h
  have ht := (h 2 (by norm_num)).summable
  rw [ofReal_ofNat] at ht
  exact ⟨ι,fun _ => c,w,finite_bases hc hw ht,h⟩
open NumberField GLPrime.QuarticField
theorem zeta_completion {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
    (h : Module.finrank ℚ K = 4) :
    ∃ (F : ℂ → ℂ) (D : ℝ → ℂ), Regular F ∧ Expansion D ∧
      ∀ s : ℝ, 1 < s → F s = (fullGamma s:ℂ) * zetaReal K s ∧
        F (1-s) = (fullGamma s:ℂ) * D s := by
  obtain ⟨F,G,hF,hG,h⟩ := Four.complete h
  exact ⟨F,fun s => ∑ C, G C s,hF,Expansion.sum _ (fun C _ => positive_expansion (hG C)),h⟩
end GLPrime.DirichletRay
end
end

-- QuarticField.Missing
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
local instance natFactMissing (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {σ : ℝ} {s : ℂ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {q : ℕ}
open OGP (Form wt)
open GLPrime.Eisen.RealTwist GLPrime.Eisen.Rankin
open PowerSeries
def bad (q : ℕ) : Finset Nat.Primes := q.primeFactors.subtype Nat.Prime
lemma bad_iff [NeZero q] (p : Nat.Primes) : p ∈ bad q ↔ p.val ∣ q := by
  change (⟨p.val,p.property⟩ : Subtype Nat.Prime) ∈ q.primeFactors.subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype,Nat.mem_primeFactors]
  simp [p.property,NeZero.ne q]
def omitPrimes (K : Type) [Field K] [NumberField K] (q : ℕ) (s : ℂ) :=
  ∏ p ∈ bad q, den K p s
lemma omit_product (K : Type) [Field K] [NumberField K] (q : ℕ) (s : ℂ) :
    HasProd (fun p => if p ∈ bad q then den K p s else 1) (omitPrimes K q s) := by
  convert hasProd_prod_of_ne_finset_one (s:=bad q) (f:=fun p => if p ∈ bad q then den K p s else 1)
    (fun p hp => ite_eq_right hp) using 1
  exact prod_congr rfl (fun _ hp => (ite_eq_left hp).symm)
  infer_instance
lemma erased_product (K : Type) [Field K] [NumberField K] (q : ℕ) (hs : 1 < σ) :
    HasProd (fun p => if p ∈ bad q then 1 else (den K p σ)⁻¹)
      (omitPrimes K q σ * zetaReal K σ) := by
  refine ((omit_product K q σ).mul (zeta_product K hs)).congr_fun (fun p => ?_)
  split <;> simp [*,den_ne _ _ hs]
lemma current_bad (hf : Form N k χ a) [NeZero q] {p : Nat.Primes} (hp : p ∈ bad q)
    (hs : 1 < s.re) : current (rank hf (1:DirichletCharacter ℂ q)) p.val s = 1 := by
  have hn : ¬ IsUnit (p.val:ZMod q) := by
    rw [ZMod.isUnit_iff_coprime,p.property.coprime_iff_not_dvd,not_not]
    exact (bad_iff _).mp hp
  have hv := current_value (p:=p.val) (rank_sum hf (1:DirichletCharacter ℂ q) hs)
  rw [at_ramified hf hn] at hv
  exact HasSum.unique hv (Value.one _)
end GLPrime.QuarticField
end
end

-- Compare.Missing
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open GLPrime.QuarticField NumberField
open GLPrime.Eisen GLPrime.Eisen.Rankin
open GLPrime.Eisen.General (regularizer archD)
variable {K : Type} [Field K] [NumberField K]
lemma omit_diff (K : Type) [Field K] [NumberField K] (q : ℕ) :
    Differentiable ℂ (omitPrimes K q) := by
  unfold omitPrimes
  refine Differentiable.fun_finsetProd fun p _ => ?_
  unfold den localDen
  refine Differentiable.fun_finsetProd fun u _ => ?_
  have hn : (p.val:ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  exact (differentiable_const _).sub
    ((differentiable_id.neg.const_cpow (.inl hn)).pow _)
lemma omit_left (K : Type) [Field K] [NumberField K] (q : ℕ) :
    Expansion fun x => omitPrimes K q (1-x) := by
  unfold omitPrimes
  refine Expansion.prod _ (fun p _ => ?_)
  unfold den localDen
  refine Expansion.prod _ (fun u _ => (Expansion.const 1).sub ?_)
  exact (nat_power p.property.pos (f:=fun x => -(1-(x:ℂ))) 1 (-1)
    (fun x => by simp;ring)).pow _
lemma omit_two (K : Type) [Field K] [NumberField K] (q : ℕ) :
    omitPrimes K q 2 ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro p _
  simpa only [ofReal_ofNat] using den_ne K p (by norm_num : (1:ℝ)<2)
lemma zeta_two (K : Type) [Field K] [NumberField K] : zetaReal K 2 ≠ 0 := by
  have hu := (zeta_series K (by norm_num : (1:ℝ)<2)).map reCLM reCLM.continuous
  have h : HasSum (fun I : Ideal (𝓞 K) => ((I.absNorm:ℝ)^2)⁻¹) (zetaReal K 2).re := by
    refine hu.congr_fun fun I => ?_
    rw [Function.comp_apply,reCLM_apply,ofReal_ofNat,cpow_neg,cpow_ofNat,
      ← ofReal_natCast,← ofReal_pow,← ofReal_inv,ofReal_re]
  have he := h.summable.le_tsum (1:Ideal (𝓞 K)) (fun _ _ => by positivity)
  rw [h.tsum_eq] at he
  intro hz
  norm_num [hz] at he
end GLPrime.RankComparison
end
end

-- Compare.Match
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open GLPrime.QuarticField NumberField
open GLPrime.Eisen GLPrime.Eisen.Rankin
open GLPrime.Eisen.General (regularizer archD)
variable {K : Type} [Field K] [NumberField K]
variable {D E : ℝ → ℂ}
def extra (K : Type) [Field K] [NumberField K] (q U k : ℕ) (z : ℂ) :=
  scale U k z * regularizer 2 z * omitPrimes K q z
lemma extra_diff (K : Type) [Field K] [NumberField K] (q k : ℕ) (hU : 0 < U) :
    Differentiable ℂ (extra K q U k) :=
  ((scale_diff hU k).mul (fun s => (Hybrid.regularizer_analytic 2 s).differentiableAt)).mul
    (omit_diff K q)
lemma extra_left (K : Type) [Field K] [NumberField K] (q k : ℕ) (hU : 0 < U) :
    Expansion (fun x => extra K q U k (1-x)) :=
  ((scale_left hU k).mul regularizer_left).mul (omit_left K q)
lemma match_right (k q U : ℕ) (K : Type) [Field K] [NumberField K] (hk : 2 ≤ k)
    (hF : ∀ x : ℝ, 1 < x → F x =
      archD U k x * regularizer 2 x * (omitPrimes K q x * zetaReal K x))
    (hG : ∀ x : ℝ, 1 < x → G x = (fullGamma x:ℂ) * zetaReal K x)
    (hx : 1 < x) :
    F x = (rise (k-1)).eval (x:ℂ) * extra K q U k x * G x := by
  rw [hF x hx,hG x hx,arch_shift U hk hx,extra]
  ring
lemma extend_match (k q : ℕ) (K : Type) [Field K] [NumberField K] (hU : 0 < U)
    (hf : Differentiable ℂ F) (hg : Regular G)
    (h : ∀ x : ℝ, 1 < x → F x = (rise (k-1)).eval (x:ℂ) * extra K q U k x * G x) :
    Set.EqOn F (fun z => (rise (k-1)).eval z * extra K q U k z * G z) region :=
  equality (fun z _ _ => hf z)
    (fun z hz ht => (((rise (k-1)).differentiableAt).mul
      (extra_diff K q k hU z)).mul (hg z hz ht)) h
lemma match_ne (k q : ℕ) (K : Type) [Field K] [NumberField K] (hU : 0 < U)
    (hG : ∀ x : ℝ, 1 < x → G x = (fullGamma x:ℂ) * zetaReal K x)
    (h : ∀ x : ℝ, 1 < x → F x = (rise (k-1)).eval (x:ℂ) * extra K q U k x * G x) :
    F 2 ≠ 0 := by
  have he := h 2 (by norm_num)
  have hg := hG 2 (by norm_num)
  rw [ofReal_ofNat] at he hg
  rw [he,hg,extra]
  exact mul_ne_zero (mul_ne_zero (rise_ne _ (by norm_num)) (mul_ne_zero
    (mul_ne_zero (scale_ne hU k 2) regularizer_two) (omit_two K q)))
    (mul_ne_zero (ofReal_ne_zero.mpr (gamma_pos (by norm_num)).ne') (zeta_two K))
end GLPrime.RankComparison
end
end

-- Compare.Contradiction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.RankComparison
open Complex GLPrime.Four GLPrime.DirichletRay
variable {U N q k : ℕ} {F G A : ℂ → ℂ} {s z : ℂ} {x : ℝ}
open GLPrime.QuarticField NumberField
open GLPrime.Eisen GLPrime.Eisen.Rankin
open GLPrime.Eisen.General (regularizer archD)
variable {K : Type} [Field K] [NumberField K]
variable {D E : ℝ → ℂ}
lemma mismatch (hk : 2 ≤ k) (hU : 0 < U) (hd : Expansion D) (he : Expansion E)
    (hA : Expansion (fun x => A (1-x))) (hf : Differentiable ℂ F) (hn : F 2 ≠ 0)
    (hF : ∀ x : ℝ, 1 < x → F (1-x) = archD U k x * D x)
    (hG : ∀ x : ℝ, 1 < x → G (1-x) = (fullGamma x:ℂ) * E x)
    (h : Set.EqOn F (fun z => (rise (k-1)).eval z * A z * G z) region) : False := by
  let P := rise (k-1)
  have hp : P.eval 1 ≠ 0 := rise_ne _ (by simp)
  have h0 : P.eval 0 = 0 := rise_zero (by omega : 0 < k-1)
  have hq : (reversed P).eval 0 ≠ 0 := by rw [reverse_eq,sub_zero];exact hp
  have h1 : (reversed P).eval 1 = 0 := by rw [reverse_eq,sub_self,h0]
  refine obstruction ((scale_right hU k).mul hd) (hA.mul he) h0 hp hq h1 ?_ ?_
  · intro x hx
    have hh : F (1-x) = P.eval (1-(x:ℂ)) * A (1-x) * G (1-x) := h (region_left hx)
    rw [hF x hx,hG x hx,arch_shift U hk hx] at hh
    apply mul_left_cancel₀ (ofReal_ne_zero.mpr (gamma_pos (show 0 < x by linarith)).ne')
    rw [reverse_eq]
    unfold P at *
    linear_combination hh
  · obtain ⟨x,hx,hz⟩ := exists_left hf hn
    refine ⟨x,hx,fun hbad => hz ?_⟩
    rw [hF x hx,arch_shift U hk hx]
    unfold P at hbad
    linear_combination (fullGamma x:ℂ) * hbad
theorem incompatible [IsTotallyComplex K] (hr : Module.finrank ℚ K = 4)
    {L : ℂ → ℂ} (hL : RealTwist.Reflected k L) (hk : 2 ≤ k) (q : ℕ)
    (h : ∀ x : ℝ, 1 < x → L x = omitPrimes K q x * zetaReal K x) : False := by
  obtain ⟨U,F,D,hU,hf,hd,hrank⟩ := hL
  obtain ⟨G,E,hg,he,hz⟩ := zeta_completion hr
  have hh := fun x hx => match_right k q U K hk
    (F:=F) (G:=G) (fun t ht => by rw [(hrank t ht).1,h t ht])
    (fun t ht => (hz t ht).1) (x:=x) hx
  have hn := match_ne k q K hU (G:=G) (fun t ht => (hz t ht).1) hh
  exact mismatch hk hU hd he (extra_left K q k hU) hf hn
    (fun t ht => (hrank t ht).2) (fun t ht => (hz t ht).2) (extend_match k q K hU hf hg hh)
end GLPrime.RankComparison
end
end

-- QuarticField.Global
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.QuarticField
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g y : GQ} {H L J : Subgroup GQ} {N k p m n : ℕ}
open NumberField
variable {K : Type} [Field K] [NumberField K]
local instance natFactGlobal (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {σ : ℝ} {s : ℂ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {q : ℕ}
open OGP (Form wt)
open GLPrime.Eisen.RealTwist GLPrime.Eisen.Rankin
open PowerSeries
theorem Matches.incomplete (h : Matches K k a) (hf : Form N k χ a) :
    ∃ (q : ℕ) (_ : NeZero q), 1 < q ∧ N ∣ q ∧ ∀ σ : ℝ, 1 < σ →
      rankinL (1:DirichletCharacter ℂ q) k a σ = omitPrimes K q σ * zetaReal K σ := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.local_factors hf)
  let q := 2*(N*M.factorial)
  have hq : 1 < q := by
    unfold q
    have := Nat.mul_pos hf.level (Nat.factorial_pos M)
    omega
  let _ : NeZero q := ⟨by omega⟩
  refine ⟨q,inferInstance,hq,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,fun σ hs => ?_⟩
  let ψ := (1:DirichletCharacter ℂ q)
  have hs' : 1 < (σ:ℂ).re := hs
  have hr := rank_sum hf ψ hs'
  rw [← rank_value hf ψ hs']
  refine HasProd.unique ((hasProd_current (rank_mul hf ψ) hr).congr_fun ?_) (erased_product K q hs)
  intro p
  symm
  split
  · exact current_bad hf (by assumption) hs'
  rename_i hp
  have hu : IsUnit (p.val:ZMod q) := (ZMod.isUnit_iff_coprime _ _).mpr
    (p.property.coprime_iff_not_dvd.mpr (mt (bad_iff p).mpr hp))
  have he : M ≤ p.val := by
    by_contra! hx
    exact hp ((bad_iff _).mpr (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (Nat.dvd_factorial p.property.pos hx.le) _) _))
  apply current_inv hr (K:=K) (p:=p.val)
  rw [Eisen.RealTwist.rank,at_tint,show ψ p.val = 1 from MulChar.one_apply hu,rescale_one,RingHom.id_apply]
  exact hM p.val he
end GLPrime.QuarticField
end
end

-- Vector.Base
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
class Setting (datum : outParam Quartic.Datum) where
  B : ℕ
  gt : 0 < B
  level : 16 * datum.L^2 ∣ B
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
open GLPrime.Line.Series (divisor_bound)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def data := (fun _ : Setting Δ₀ => Δ₀) Λ
def base := Λ.B
instance : NeZero base := ⟨Λ.gt.ne'⟩
lemma base_pos : 0 < base := Λ.gt
lemma base_wide : 16 ∣ base := dvd_trans (dvd_mul_right _ _) Λ.level
lemma base_level : data.L^2 ∣ base := dvd_trans (dvd_mul_left _ _) Λ.level
namespace Sym
def assigned (p j : ℕ) : ℂ :=
  if p ∣ base then if 3 ∣ j then 1 else 0 else Quartic.coeff data (p^j)
def coeff (_ : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod assigned,by simp⟩
lemma coeff_eq (m : ℕ) (hn : n ≠ 0) : coeff m n = n.factorization.prod assigned :=
  ite_eq_right hn
lemma coeff_pow (m : ℕ) (hp : p.Prime) (j : ℕ) :
    coeff m (p^j) = assigned p j := by
  rw [coeff_eq m (pow_ne_zero _ hp.ne_zero),hp.factorization_pow,
    Finsupp.prod_single_index (by simp [assigned,Quartic.coeff_one] : assigned p 0 = 1)]
theorem coeff_mul (m : ℕ) : (coeff m).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [coeff_eq m one_ne_zero];simp,fun {a b} ha hb hc => ?_⟩
  rw [coeff_eq m (mul_ne_zero ha hb),coeff_eq m ha,coeff_eq m hb,
    Nat.factorization_mul_of_coprime hc,Finsupp.prod_add_index_of_disjoint hc.disjoint_primeFactors]
lemma coeff_bound (m n : ℕ) : ‖coeff m n‖ ≤ Quartic.tauD n ^ 2 := by
  refine divisor_bound (a:=coeff m) ArithmeticFunction.map_zero
    (fun _ _ => (coeff_mul _).map_mul_of_coprime) (fun p hp j => ?_) n
  rw [coeff_pow _ hp,assigned]
  split
  · split
    · rw [norm_one]
      exact one_le_pow₀ (by simp)
    rw [norm_zero]
    positivity
  rw [Quartic.coeff_eq]
  exact Quartic.coeff_power data hp j
lemma coeff_clean (m : ℕ) (hn : n.Coprime base) : coeff m n = Quartic.coeff data n := by
  by_cases hz : n = 0
  · simp [hz]
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ (coeff_mul _) hz,
    ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ (Quartic.coeff_mul _) hz]
  unfold Finsupp.prod
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨h,hp,_⟩ := Nat.mem_primeFactors.mp hp
  have hd := h.coprime_iff_not_dvd.mp (hn.of_dvd_left hp)
  dsimp only
  rw [coeff_pow _ h,assigned,ite_eq_right hd]
end Sym
end GLPrime.Eisen.Higher
end
end

-- Vector.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed
open GLPrime.Line.Series (divisor_bound)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
namespace Square
open GLPrime.Eisen.Higher.Sym
def localA (p : Nat.Primes) (j : ℕ) := Sym.coeff 2 (p.val^j)
def trace (p : Nat.Primes) := Sym.coeff 2 p.val
variable (p' : Nat.Primes)
theorem a_zero : localA p' 0 = 1 := by simp [localA,(coeff_mul 2).map_one]
theorem a_one : localA p' 1 = trace p' := by simp [localA,trace]
lemma away (hd : ¬p'.val ∣ base) : ¬p'.val ∣ data.L :=
  fun h => hd ((h.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans base_level)
lemma at_power (hd : ¬p'.val ∣ base) (j : ℕ) :
    localA p' j = Adjoint.A data.k data.c (p'.val^j) := by
  rw [localA,coeff_pow _ p'.property,assigned,ite_eq_right hd,Quartic.coeff_eq]
lemma trace_good (hd : ¬p'.val ∣ base) :
    trace p' = Periodic.a₁ data.k data.c p'.val := by
  rw [← a_one,at_power _ hd,pow_one,Periodic.A_prime _ _ data.form p'.property]
lemma trace_bad (hd : p'.val ∣ base) : trace p' = 0 := by
  rw [← a_one,localA,coeff_pow _ p'.property,assigned,ite_eq_left hd]
  norm_num
theorem a_two : localA p' 2 = trace p'^2 - trace p' := by
  by_cases hd : p'.val ∣ base
  · rw [trace_bad _ hd,localA,coeff_pow _ p'.property,assigned,ite_eq_left hd]
    norm_num
  rw [at_power _ hd,trace_good _ hd,Periodic.A_two _ _ data.form p'.property,
    Periodic.A_prime _ _ data.form p'.property,Periodic.a₂,ite_eq_right (away _ hd)]
  ring
theorem a_rec (k : ℕ) :
    localA p' (k+3) = trace p' * localA p' (k+2) - trace p' * localA p' (k+1) + localA p' k := by
  by_cases hd : p'.val ∣ base
  · rw [trace_bad _ hd,zero_mul,zero_mul,sub_zero,zero_add]
    simp only [localA,coeff_pow _ p'.property,assigned,ite_eq_left hd]
    simp only [show 3 ∣ k + 3 ↔ 3 ∣ k by omega]
  simp only [at_power _ hd,trace_good _ hd]
  rw [Periodic.A_recur _ _ data.form p'.property,Periodic.a₂,Periodic.a₃,
    ite_eq_right (away _ hd),ite_eq_right (away _ hd)]
  ring
end Square
end GLPrime.Eisen.Higher
end
end

-- Vector.Additive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Quartic.Select (mu mu_sum)
namespace Sieve
def phase (x : ℝ) := cexp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
variable {q : ℕ} [NeZero q]
theorem nat_mod_sum {E : Type*} [AddCommMonoid E] (f : ZMod q → E) :
    (∑ a ∈ range q, f a) = ∑ a, f a := by
  apply sum_bij (fun (a : ℕ) _ => (a:ZMod q))
  · intro a ha; exact mem_univ _
  · intro a ha b hb h
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (mem_range.mp ha),
      Nat.mod_eq_of_lt (mem_range.mp hb)] at h
    exact h
  · intro b _
    exact ⟨b.val,mem_range.mpr b.val_lt,ZMod.natCast_zmod_val b⟩
  intro a _
  rfl
theorem nat_phase (q : ℕ) [NeZero q] (n a : ℕ) :
    phase ((n:ℝ)*((a:ℝ)/q)) = ZMod.stdAddChar ((n:ZMod q) * (a:ZMod q)) := by
  have ht := ZMod.toCircle_natCast (N:=q) (n*a)
  rw [Nat.cast_mul] at ht
  rw [ZMod.stdAddChar_apply,ht,phase]
  push_cast
  congr 1
  ring
end Sieve
theorem cop_indicator (b : ℕ) [NeZero b] (n : ℕ) :
    (if n.Coprime b then (1:ℂ) else 0) =
      ∑ g ∈ b.divisors, if g ∣ n then mu g else 0 := by
  have he : (b.divisors.filter (· ∣ n)) = (n.gcd b).divisors := by
    ext g
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_gcd_iff]
    have hn := (Nat.gcd_pos_of_pos_right n (NeZero.pos b)).ne'
    simp [hn,NeZero.ne b,and_comm]
  rw [← sum_filter,he,mu_sum]
end GLPrime.Eisen.Higher
end
end

-- Vector.VPhase
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def phase (K n a : ℕ) := Sieve.phase ((n:ℝ)*((a:ℝ)/K))
theorem phase_std (K : ℕ) [NeZero K] (n a : ℕ) :
    phase K n a = ZMod.stdAddChar ((n:ZMod K) * (a:ZMod K)) := Sieve.nat_phase _ _ _
theorem phase_scale {K q d : ℕ} (hd : d ≠ 0) (h : K = d*q) (n a : ℕ) :
    phase K (d*n) a = phase q n a := by
  have hh : (d:ℝ) ≠ 0 := by exact_mod_cast hd
  unfold phase
  rw [h,Nat.cast_mul,Nat.cast_mul]
  congr 1
  rw [← mul_div_assoc,mul_assoc,mul_div_mul_left _ _ hh,mul_div_assoc]
theorem phase_comm (K n a : ℕ) : phase K n a = phase K a n := by
  unfold phase
  congr 1
  ring
theorem phase_scale_right {K q d : ℕ} (hd : d ≠ 0) (h : K = d*q) (n a : ℕ) :
    phase K n (d*a) = phase q n a := by rw [phase_comm,phase_scale hd h,phase_comm]
theorem period_sum {v : ℕ} (f : ℕ → ℂ) (hf : ∀ n, f (n+v) = f n) (h : ℕ) :
    (∑ n ∈ range (v*h), f n) = h * ∑ n ∈ range v, f n := by
  induction h with
  | zero => simp
  | succ h ih =>
    have step (n r : ℕ) : f (v*r+n) = f n := by
      induction r with
      | zero => simp
      | succ r ih => rw [Nat.mul_succ,add_right_comm,hf,ih]
    rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp_rw [step]
theorem restrict_sum {g h n : ℕ} (hg : 0 < g) (he : n = g*h) (f : ℕ → ℂ) :
    (∑ a ∈ range n with g ∣ a, f a) = ∑ b ∈ range h, f (g*b) := by
  symm
  refine sum_bij (fun a _ => g*a) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    exact mem_filter.mpr ⟨mem_range.mpr (he.symm ▸ Nat.mul_lt_mul_of_pos_left
      (mem_range.mp ha) hg),dvd_mul_right _ _⟩
  · intro a _ b _ e
    exact Nat.eq_of_mul_eq_mul_left hg e
  intro a ha
  obtain ⟨ha,⟨b,rfl⟩⟩ := mem_filter.mp ha
  rw [mem_range,he] at ha
  exact ⟨b,mem_range.mpr (Nat.lt_of_mul_lt_mul_left ha),rfl⟩
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VGauss
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v h : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
def bigGauss (h n : ℕ) := ∑ a ∈ range (v*h), χ a * phase (v*h) n a
theorem bigGauss_zero [NeZero h] {n : ℕ} (hn : ¬ h ∣ n) : bigGauss χ h n = 0 := by
  let f := ZMod.castHom (dvd_mul_right v h) (ZMod v)
  let F (x : ZMod (v*h)) := χ (f x) * ZMod.stdAddChar ((n:ZMod (v*h))*x)
  have he : bigGauss χ h n = ∑ x, F x := by
    rw [bigGauss,← Sieve.nat_mod_sum]
    simp only [F,map_natCast,phase_std]
  rw [he]
  have hr : (∑ x, F x) = (∑ x, F x) * ZMod.stdAddChar ((n:ZMod (v*h))*(v:ZMod (v*h))) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (v:ZMod (v*h))) F]
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    simp [F,ZMod.natCast_self,mul_add,AddChar.map_add_eq_mul,mul_assoc]
  have hu : ZMod.stdAddChar ((n:ZMod (v*h))*(v:ZMod (v*h))) ≠ 1 := by
    rw [← (ZMod.stdAddChar (N:=v*h)).map_zero_eq_one,ne_eq,ZMod.injective_stdAddChar.eq_iff,
      ← Nat.cast_mul,ZMod.natCast_eq_zero_iff,mul_comm n,Nat.mul_dvd_mul_iff_left (NeZero.pos v)]
    exact hn
  exact (mul_eq_zero.mp (by rw [mul_sub,mul_one,← hr,sub_self] :
    (∑ x, F x) * (ZMod.stdAddChar ((n:ZMod (v*h))*(v:ZMod (v*h)))-1) = 0)).resolve_right (sub_ne_zero.mpr hu)
theorem bigGauss_eq (hp : χ.IsPrimitive) (h : ℕ) [NeZero h] (n : ℕ) :
    bigGauss χ h (h*n) = h * (χ⁻¹ n * Rankin.gauss χ) := by
  rw [bigGauss]
  simp_rw [phase_scale (NeZero.ne h) (mul_comm v h)]
  rw [period_sum (v:=v) _ (fun k => by simp [phase_std,ZMod.natCast_self]),
    ← Rankin.gauss_shift χ hp,Rankin.phaseSum,← Sieve.nat_mod_sum]
  congr 1
  exact sum_congr rfl fun a _ => by rw [phase_std,mul_comm]
theorem bigGauss_eval (hp : χ.IsPrimitive) (h : ℕ) [NeZero h] (n : ℕ) :
    bigGauss χ h n = if h ∣ n then h * (χ⁻¹ (↑(n/h)) * Rankin.gauss χ) else 0 := by
  split
  next he =>
    obtain ⟨b,rfl⟩ := he
    rw [Nat.mul_div_cancel_left _ (NeZero.pos h),bigGauss_eq χ hp]
  next he => exact bigGauss_zero χ he
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VUnits
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def units (q : ℕ) := (range q).filter fun n => n.Coprime q
def rep (q a : ℕ) := ((a:ZMod q)⁻¹).val
theorem mem_units {q a : ℕ} : a ∈ units q ↔ a < q ∧ a.Coprime q := by
  simp only [units,mem_filter,mem_range]
variable {q a v b : ℕ} [NeZero q]
theorem rep_nat (q a : ℕ) [NeZero q] : (rep q a : ZMod q) = (a:ZMod q)⁻¹ :=
  ZMod.natCast_zmod_val _
theorem rep_units (ha : a ∈ units q) : rep q a ∈ units q := by
  rw [mem_units,← ZMod.isUnit_iff_coprime,rep_nat]
  have he := ZMod.coe_mul_inv_eq_one _ (mem_units.mp ha).2
  exact ⟨ZMod.val_lt _,⟨⟨_,a,by rw [mul_comm]; exact he,he⟩,rfl⟩⟩
theorem rep_rep (ha : a ∈ units q) : rep q (rep q a) = a := by
  rw [rep,rep_nat,ZMod.inv_eq_of_mul_eq_one _ _ (a:ZMod q) (by
    rw [mul_comm];exact ZMod.coe_mul_inv_eq_one _ (mem_units.mp ha).2)]
  exact ZMod.val_natCast_of_lt (mem_units.mp ha).1
theorem rep_char (χ : DirichletCharacter ℂ q) (ha : a ∈ units q) :
    χ (rep q a : ZMod q) = χ⁻¹ a := by
  have hu := (ZMod.isUnit_iff_coprime a q).mpr (mem_units.mp ha).2
  rw [rep_nat,MulChar.inv_apply,ZMod.inv_eq_of_mul_eq_one q _ _ (Ring.mul_inverse_cancel _ hu)]
theorem reverse (χ : DirichletCharacter ℂ q) (n : ℕ) :
    (∑ a ∈ units q, χ a * phase q n (rep q a)) =
      ∑ a ∈ range q, χ⁻¹ a * phase q n a := by
  trans ∑ a ∈ units q, χ⁻¹ a * phase q n a
  · symm
    refine sum_bij (fun a _ => rep q a) (fun a ha => rep_units ha) ?_ ?_ ?_
    · intro a ha b hb h
      simpa only [rep_rep ha,rep_rep hb] using congrArg (rep q) h
    · exact fun a ha => ⟨_,rep_units ha,rep_rep ha⟩
    intro a ha
    rw [rep_rep ha,rep_char χ ha]
  rw [units,sum_filter]
  apply sum_congr rfl
  intro a _
  split
  · rfl
  next h => rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime a q).mp h),zero_mul]
theorem lift_units (χ : DirichletCharacter ℂ v)
    [NeZero v] (ha : a ∈ units (v*b)) :
    Quartic.Select.lift b χ a = χ a := by
  rw [Quartic.Select.lift,Quartic.lifted_apply χ _ rfl,ite_eq_left
    (Nat.Coprime.of_dvd_right (dvd_mul_left b v) (mem_units.mp ha).2)]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VInduce
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v b : ℕ} [NeZero v] (χ : DirichletCharacter ℂ v)
theorem induce [NeZero b] (n : ℕ) :
    (∑ a ∈ range (v*b), Quartic.Select.lift b χ a * phase (v*b) n a) =
      ∑ g ∈ b.divisors, mu g * χ g * bigGauss χ (b/g) n := by
  have hl (a : ℕ) : Quartic.Select.lift b χ a * phase (v*b) n a =
      ∑ g ∈ b.divisors, if g ∣ a then mu g * (χ a * phase (v*b) n a) else 0 := by
    rw [Quartic.Select.lift,Quartic.lifted_apply χ _ rfl]
    rw [show (if a.Coprime b then χ a else 0) = (if a.Coprime b then (1:ℂ) else 0) * χ a
      by split <;> simp,cop_indicator,mul_assoc,sum_mul]
    apply sum_congr rfl
    intro g _
    split <;> simp
  simp_rw [hl]
  rw [sum_comm]
  apply sum_congr rfl
  intro g hg
  have he : v*b=g*(v*(b/g)) := by rw [mul_left_comm,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hg)]
  have hpos := Nat.pos_of_mem_divisors hg
  rw [← sum_filter,restrict_sum hpos he,bigGauss,mul_sum]
  exact sum_congr rfl fun a _ => by
    rw [phase_scale_right hpos.ne' he,Nat.cast_mul,map_mul];ring
theorem induced_reverse [NeZero b] (hp : χ.IsPrimitive) (n : ℕ) :
    (∑ a ∈ units (v*b), χ a * phase (v*b) n (rep (v*b) a)) =
      ∑ g ∈ b.divisors, mu g * χ⁻¹ g *
        if b/g ∣ n then (↑(b/g):ℂ) * (χ (↑(n/(b/g))) * Rankin.gauss χ⁻¹) else 0 := by
  trans (∑ a ∈ units (v*b), Quartic.Select.lift b χ a * phase (v*b) n (rep (v*b) a))
  · exact sum_congr rfl fun a ha => by rw [lift_units _ ha]
  rw [reverse,show (Quartic.Select.lift b χ)⁻¹ = Quartic.Select.lift b χ⁻¹ by rw [Quartic.Select.lift,Quartic.Select.lift,map_inv],
    induce]
  refine sum_congr rfl fun g hg => ?_
  haveI : NeZero (b/g) := ⟨(Nat.div_pos
    (Nat.le_of_dvd (NeZero.pos b) (Nat.dvd_of_mem_divisors hg)) (Nat.pos_of_mem_divisors hg)).ne'⟩
  rw [bigGauss_eval _ hp.inv,inv_inv]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VOrbit
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
open Quartic.Select (mu)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {v e g : ℕ}
theorem one_orbit (h : g ∈ e.divisors) (v : ℕ) (F : ℕ → ℂ) :
    (∑ r ∈ range (v*e), if r.gcd e = g then F r else 0) =
    ∑ a ∈ range (v*(e/g)), if a.Coprime (e/g) then F (g*a) else 0 := by
  have hg := Nat.pos_of_mem_divisors h
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h)
  have ht : v*e=g*(v*(e/g)) := by rw [mul_left_comm,he]
  let f (r : ℕ) := if r.gcd e = g then F r else 0
  have hf : (∑ r ∈ range (v*e), f r) = ∑ r ∈ range (v*e) with g ∣ r, f r := by
    symm
    apply sum_subset (filter_subset _ _)
    intro r hr h'
    unfold f
    apply ite_eq_right
    intro hh
    exact h' (mem_filter.mpr ⟨hr,hh ▸ Nat.gcd_dvd_left r e⟩)
  rw [restrict_sum hg ht] at hf
  refine hf.trans (sum_congr rfl fun a _ => ?_)
  have hx : (g*a).gcd e = g * (a.gcd (e/g)) := by
    conv_lhs => rw [← he,Nat.gcd_mul_left]
  simp only [f,hx,Nat.Coprime,show g * a.gcd (e/g) = g ↔ a.gcd (e/g) = 1 by
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hg (h.trans (mul_one g).symm),fun h => by rw [h,mul_one]⟩]
theorem orbits (he : e ≠ 0) (χ : DirichletCharacter ℂ v) (F : ℕ → ℂ) :
    (∑ r ∈ range (v*e), χ r * F r) =
      ∑ g ∈ e.divisors, χ g * ∑ a ∈ units (v*(e/g)), χ a * F (g*a) := by
  trans ∑ g ∈ e.divisors, ∑ r ∈ range (v*e), if r.gcd e = g then χ r * F r else 0
  · rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp [Nat.mem_divisors,he,Nat.gcd_dvd_right]
  apply sum_congr rfl
  intro g hg
  rw [one_orbit hg v (fun r => χ r * F r),units,sum_filter,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Nat.coprime_mul_iff_right,Nat.cast_mul,map_mul]
  by_cases h : a.Coprime v
  · split_ifs <;> first | ring1 | tauto
  simp [h,MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime a v).mp h)]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VDivisors
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {d e d' e' : ℕ}
def shared (d e : ℕ) (f : ℕ → ℕ → ℕ → ℂ) :=
  ∑ a ∈ (d.gcd e).divisors, f a (d/a) (e/a)
theorem split_divisors {m n : ℕ} (h : m.Coprime n) (g : ℕ → ℂ) :
    (∑ a ∈ (m*n).divisors, g a) =
      ∑ a ∈ m.divisors, ∑ b ∈ n.divisors, g (a*b) := by
  have hh := Quartic.sum_split h (fun a _ => g a)
  rw [Nat.sum_divisorsAntidiagonal (fun a _ => g a),
    Nat.sum_divisorsAntidiagonal (fun a _ => ∑ b ∈ n.divisorsAntidiagonal, g (a*b.1))] at hh
  refine hh.trans (sum_congr rfl fun a _ => ?_)
  exact Nat.sum_divisorsAntidiagonal (fun b _ => g (a*b))
theorem gcd_split (h : (d*e).Coprime (d'*e')) :
    (d*d').gcd (e*e') = d.gcd e * d'.gcd e' := by
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at h
  rw [h.2.2.gcd_mul,h.1.2.gcd_mul_left_cancel,h.2.1.symm.gcd_mul_right_cancel]
theorem shared_split (h : (d*e).Coprime (d'*e')) (f : ℕ → ℕ → ℕ → ℂ) :
    shared (d*d') (e*e') f =
      ∑ a ∈ (d.gcd e).divisors, ∑ b ∈ (d'.gcd e').divisors,
        f (a*b) (d/a*(d'/b)) (e/a*(e'/b)) := by
  have hc := Nat.Coprime.of_dvd_left ((Nat.gcd_dvd_left d e).trans (dvd_mul_right _ _))
    (Nat.Coprime.of_dvd_right ((Nat.gcd_dvd_left d' e').trans (dvd_mul_right _ _)) h)
  rw [shared,gcd_split h,split_divisors hc]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have ha' := Nat.dvd_of_mem_divisors ha
  have hb' := Nat.dvd_of_mem_divisors hb
  rw [Nat.mul_div_mul_comm (ha'.trans (Nat.gcd_dvd_left _ _)) (hb'.trans (Nat.gcd_dvd_left _ _)),
    Nat.mul_div_mul_comm (ha'.trans (Nat.gcd_dvd_right _ _)) (hb'.trans (Nat.gcd_dvd_right _ _))]
theorem shared_pow (p : Nat.Primes) (i j : ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
    shared (p.val^i) (p.val^j) f =
    ∑ l ∈ range (min i j+1), f (p.val^l) (p.val^(i-l)) (p.val^(j-l)) := by
  have hg : (p.val^i).gcd (p.val^j) = p.val^(min i j) := by
    rcases le_total i j with h|h
    · rw [min_eq_left h,Nat.gcd_eq_left (pow_dvd_pow _ h)]
    rw [min_eq_right h,Nat.gcd_eq_right (pow_dvd_pow _ h)]
  rw [shared,hg,Nat.sum_divisors_prime_pow p.property]
  refine sum_congr rfl fun l hl => ?_
  have := mem_range.mp hl
  rw [Nat.pow_div (by omega) p.property.pos,Nat.pow_div (by omega) p.property.pos]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VMobius
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
open Quartic.Select (mu)
def double (d e : ℕ) (f : ℕ → ℕ → ℂ) :=
  shared d e fun l v w => mu l * f v w
theorem mu_one : mu 1 = 1 := by simp [mu]
theorem mu_mul {d e : ℕ} (h : d.Coprime e) : mu (d*e) = mu d * mu e := by
  simp only [mu,ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,Int.cast_mul]
theorem double_pow (p : Nat.Primes) (i j : ℕ) (f : ℕ → ℕ → ℂ) :
    double (p.val^i) (p.val^j) f = f (p.val^i) (p.val^j) -
      if i = 0 ∨ j = 0 then 0 else f (p.val^(i-1)) (p.val^(j-1)) := by
  rw [double,shared_pow,sum_range_succ']
  simp only [mu_one,pow_zero,Nat.sub_zero,one_mul]
  by_cases hz : i = 0 ∨ j = 0
  · rw [ite_eq_left hz,show min i j = 0 by omega,sum_range_zero];ring
  rw [ite_eq_right hz,sum_eq_single 0]
  · simp [mu,ArithmeticFunction.moebius_apply_prime p.property];ring
  · intro k _ hk
    rw [mu,ArithmeticFunction.moebius_apply_prime_pow p.property (by omega),
      ite_eq_right (by omega),Int.cast_zero,zero_mul]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim
theorem double_mul {d e d' e' : ℕ} (h : (d*e).Coprime (d'*e')) (g f f' : ℕ → ℕ → ℂ)
    (hf : ∀ a b a' b', a ∣ d → b ∣ e → a' ∣ d' → b' ∣ e' →
      g (a*a') (b*b') = f a b * f' a' b') :
    double (d*d') (e*e') g = double d e f * double d' e' f' := by
  unfold double
  rw [shared_split h,shared,shared,sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have hu := (Nat.dvd_of_mem_divisors ha).trans (Nat.gcd_dvd_left _ _)
  have hv := (Nat.dvd_of_mem_divisors hb).trans (Nat.gcd_dvd_left _ _)
  have hu' := (Nat.dvd_of_mem_divisors ha).trans (Nat.gcd_dvd_right _ _)
  have hv' := (Nat.dvd_of_mem_divisors hb).trans (Nat.gcd_dvd_right _ _)
  have hc := Nat.Coprime.of_dvd_left (hu.trans (dvd_mul_right _ _))
    (Nat.Coprime.of_dvd_right (hv.trans (dvd_mul_right _ _)) h)
  rw [mu_mul hc,hf _ _ _ _ (Nat.div_dvd_of_dvd hu) (Nat.div_dvd_of_dvd hu')
    (Nat.div_dvd_of_dvd hv) (Nat.div_dvd_of_dvd hv'),mul_mul_mul_comm]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VSequence
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable (p : Nat.Primes)
def a : ℕ → ℂ
  | 0 => 0
  | 1 => 0
  | k+2 => localA p k
@[simp] theorem a0 : a p 0 = 0 := rfl
@[simp] theorem a1 : a p 1 = 0 := rfl
@[simp] theorem a2 : a p 2 = 1 := a_zero p
@[simp] theorem a3 : a p 3 = Square.trace p := a_one p
theorem step (i : ℕ) :
    a p (i+3) = Square.trace p * a p (i+2) - Square.trace p * a p (i+1) + a p i := by
  match i with
  | 0 => simp
  | 1 => norm_num [a,a_two,a_one,a_zero];ring
  | i+2 => exact a_rec _ _
theorem addition (i j : ℕ) :
    a p (i+j+4) = a p (i+3) * a p (j+3) - Square.trace p * a p (i+2) * a p (j+2) +
      a p (i+1) * a p (j+2) + a p (i+2) * a p (j+1) ∧
    a p (i+j+3) = a p (i+2) * a p (j+3) + a p (i+3) * a p (j+2) -
      Square.trace p * a p (i+2) * a p (j+2) + a p (i+1)*a p (j+1) ∧
    a p (i+j+2) = a p (i+2) * a p (j+2) + a p (i+1) * a p (j+3) -
      Square.trace p * a p (i+1) * a p (j+2) + a p i * a p (j+1) := by
  induction i with
  | zero =>
    simp only [zero_add,a0,a1,a2,a3]
    rw [step p (j+1)]
    constructor
    · ring
    constructor <;> ring
  | succ i ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    rw [Nat.succ_add]
    rw [show (i+j).succ+4 = (i+j+2)+3 by omega,step,h₁,h₂,h₃,
      show i.succ+3 = (i+1)+3 by omega,step p (i+1),step p i]
    refine ⟨?_,?_,?_⟩ <;> ring
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VIndex
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
def A (d e : ℕ) := double d e fun m n => Sym.coeff 2 m * Sym.coeff 2 n
theorem symm (d e : ℕ) : A d e = A e d := by
  unfold A double shared
  rw [Nat.gcd_comm d e]
  exact sum_congr rfl fun i _ => by dsimp only; ring
theorem A_one (n : ℕ) : A n 1 = Sym.coeff 2 n := by
  simp [A,double,shared,mu_one,(coeff_mul 2).map_one]
theorem A_zero (n : ℕ) : A n 0 = 0 := by simp [A,double,shared]
theorem A_mul {d e d' e' : ℕ} (h : (d*e).Coprime (d'*e')) :
    A (d*d') (e*e') = A d e * A d' e' := by
  apply double_mul h
  intro a b a' b' ha hb ha' hb'
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at h
  rw [(coeff_mul 2).map_mul_of_coprime (h.1.1.of_dvd_left ha |>.of_dvd_right ha'),
    (coeff_mul 2).map_mul_of_coprime (h.2.2.of_dvd_left hb |>.of_dvd_right hb'),mul_mul_mul_comm]
theorem A_pow (p : Nat.Primes) (i j : ℕ) :
    A (p.val^i) (p.val^j) = a p (i+2)*a p (j+2) - a p (i+1)*a p (j+1) := by
  rw [A,double_pow]
  cases i <;> cases j <;> simp [a,localA]
def left (d e n : ℕ) := shared e n fun l b c => A (d*l) (b*c)
def right (d e n : ℕ) := double d n fun b c => A b e * Sym.coeff 2 c
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VSplit
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {d e n x y z : ℕ}
theorem left_dvd {l : ℕ} (hl : l ∈ (e.gcd n).divisors) :
    d*l*(e/l*(n/l)) ∣ d*e*n := by
  have hc := Nat.dvd_of_mem_divisors hl
  have he := Nat.mul_div_cancel' (hc.trans (Nat.gcd_dvd_left _ _))
  have hn := Nat.mul_div_cancel' (hc.trans (Nat.gcd_dvd_right _ _))
  exact ⟨l,by
    rw [show d*l*(e/l*(n/l))*l = d*(l*(e/l))*(l*(n/l)) by ring,he,hn]⟩
theorem left_mul (h : (d*e*n).Coprime (x*y*z)) :
    left (d*x) (e*y) (n*z) = left d e n * left x y z := by
  have hc := h
  rw [mul_assoc d,mul_assoc x] at hc
  have hg := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp hc).2).2
  unfold left
  rw [shared_split hg,shared,shared,sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  have hm := Nat.Coprime.of_dvd_left (left_dvd (d:=d) ha)
    (Nat.Coprime.of_dvd_right (left_dvd (d:=x) hb) h)
  rw [mul_mul_mul_comm d x,mul_mul_mul_comm (e/a),A_mul hm]
theorem right_mul (h : (d*e*n).Coprime (x*y*z)) :
    right (d*x) (e*y) (n*z) = right d e n * right x y z := by
  have hc := h
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right] at hc
  apply double_mul (by simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right];tauto)
  intro a b a' b' ha hb ha' hb'
  have hA := Nat.Coprime.of_dvd_left (mul_dvd_mul_right ha e)
    (Nat.Coprime.of_dvd_right (mul_dvd_mul_right ha' y)
      ((h.coprime_mul_right).coprime_mul_right_right))
  have hB := Nat.Coprime.of_dvd_left hb
    (Nat.Coprime.of_dvd_right hb' ((h.coprime_mul_left).coprime_mul_left_right))
  rw [A_mul hA,(coeff_mul 2).map_mul_of_coprime hB,mul_mul_mul_comm]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VTriple
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem triple_induct (P : ℕ → ℕ → ℕ → Prop)
    (power : ∀ p : Nat.Primes, ∀ i j k : ℕ, P (p.val^i) (p.val^j) (p.val^k))
    (mul : ∀ d e n a b c, (d*e*n).Coprime (a*b*c) →
      P d e n → P a b c → P (d*a) (e*b) (n*c))
    (d e n : ℕ) (hd : d ≠ 0) (he : e ≠ 0) (hn : n ≠ 0) : P d e n := by
  suffices ∀ r : ℕ, ∀ d e n, d*e*n = r → d ≠ 0 → e ≠ 0 → n ≠ 0 → P d e n by
    exact this _ d e n rfl hd he hn
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro a b c hr ha hb hc
    subst r
    by_cases ht : a*b*c = 1
    · have hab := Nat.eq_one_of_mul_eq_one_right ht
      rw [Nat.eq_one_of_mul_eq_one_right hab,Nat.eq_one_of_mul_eq_one_left hab,
        Nat.eq_one_of_mul_eq_one_left ht]
      simpa only [pow_zero] using power ⟨2,Nat.prime_two⟩ 0 0 0
    obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd ht
    let i := a.factorization q
    let j := b.factorization q
    let k := c.factorization q
    let u := (a/q^i)*(b/q^j)*(c/q^k)
    have h : q.Coprime u := (Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨Nat.coprime_ordCompl hq ha,Nat.coprime_ordCompl hq hb⟩,Nat.coprime_ordCompl hq hc⟩)
    have h₁ : q^i * (a/q^i) = a := Nat.ordProj_mul_ordCompl_eq_self a q
    have h₂ : q^j * (b/q^j) = b := Nat.ordProj_mul_ordCompl_eq_self b q
    have h₃ : q^k * (c/q^k) = c := Nat.ordProj_mul_ordCompl_eq_self c q
    have hu : (q^i*q^j*q^k)*u = a*b*c := by
      unfold u
      rw [mul_mul_mul_comm,mul_mul_mul_comm (q^i),h₁,h₂,h₃]
    have h₀ := mul_ne_zero (mul_ne_zero ha hb) hc
    have hp := hq.factorization_pos_of_dvd h₀ hq'
    rw [Nat.factorization_mul (mul_ne_zero ha hb) hc,Nat.factorization_mul ha hb,
      Finsupp.add_apply,Finsupp.add_apply] at hp
    have hlt : u < a*b*c := by
      apply lt_of_lt_of_eq _ hu
      rw [← pow_add,← pow_add]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero
        (mul_ne_zero_iff.mp (hu.trans_ne h₀)).2) (one_lt_pow₀ hq.one_lt hp.ne')
    have h' : (q^i*q^j*q^k).Coprime u := by rw [← pow_add,← pow_add];exact h.pow_left _
    have hh := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (hu.trans_ne h₀)).2
    have hh' := mul_ne_zero_iff.mp hh.1
    have hP := mul _ _ _ _ _ _ h' (power ⟨q,hq⟩ i j k) (ih u hlt _ _ _ rfl hh'.1 hh'.2 hh.2)
    rwa [h₁,h₂,h₃] at hP
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VDet
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable (p : Nat.Primes)
def det (i j : ℕ) := a p (i+1)*a p (j+1) - a p i*a p j
def side (i j k : ℕ) := det p (i+1) (j+1)*a p (k+2) - det p i (j+1)*a p (k+1)
theorem det_zero (i : ℕ) : det p 0 i = 0 := by simp [det]
theorem side_rec (i j k : ℕ) :
    side p i (j+1) (k+1) =
      det p (i+1) (j+k+3) + side p (i+1) j k := by
  obtain ⟨h₁,h₂,_⟩ := addition p j k
  unfold side det
  rw [h₁,h₂,step p i]
  ring
theorem side_left (i k : ℕ) :
    side p i 0 k = det p (i+1) (k+1) := by
  simp [side,det]
theorem side_right (i j : ℕ) :
    side p i j 0 = det p (i+1) (j+1) := by
  simp [side]
theorem telescoping (i j k : ℕ) :
    (∑ l ∈ range (min j k+1), det p (i+l+1) (j-l+(k-l)+1)) = side p i j k := by
  induction j generalizing i k with
  | zero => simp [side_left]
  | succ j ih =>
    cases k with
    | zero => simp [side_right]
    | succ k =>
      rw [show min (j+1) (k+1) = min j k+1 by omega,sum_range_succ',side_rec,← ih]
      simp only [Nat.sub_zero,Nat.add_zero,Nat.succ_sub_succ_eq_sub]
      rw [add_comm _ (det _ _ _),show j+1+(k+1)+1=j+k+3 by omega]
      congr 1
      exact sum_congr rfl fun l _ => by rw [show i+(l+1)=i+1+l by omega]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VLocal
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem det_eq (p : Nat.Primes) (i j : ℕ) :
    A (p.val^i) (p.val^j) = det p (i+1) (j+1) := A_pow p i j
theorem left_pow (p : Nat.Primes) (i j k : ℕ) :
    left (p.val^i) (p.val^j) (p.val^k) = side p i j k := by
  rw [left,shared_pow,← telescoping]
  refine sum_congr rfl fun l _ => ?_
  rw [← pow_add,← pow_add,det_eq]
theorem right_pow (p : Nat.Primes) (i j k : ℕ) :
    right (p.val^i) (p.val^j) (p.val^k) = side p i j k := by
  rw [right,double_pow,side]
  rw [det_eq]
  by_cases h : i = 0 ∨ k = 0
  · rw [ite_eq_left h]
    rcases h with h|h
    · rw [h,det_zero,zero_mul];rfl
    rw [h,show a p (0+1) = 0 from a1 p,mul_zero];rfl
  rw [ite_eq_right h,det_eq,show i-1+1=i by omega]
  have hh : a p (k+1) = Sym.coeff 2 (p.val^(k-1)) := by
    rw [show k+1=k-1+2 by omega]
    rfl
  rw [hh]
  rfl
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VHecke
section
namespace GLPrime.Eisen.Higher.Voronoi
open Quartic.Select (mu)
open Finset GLPrime.Eisen.Higher.Sym
noncomputable section
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
theorem hecke {d e n : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hn : n ≠ 0) :
    (∑ a ∈ (e.gcd n).divisors, A (d*a) (e/a*(n/a))) =
    ∑ l ∈ (d.gcd n).divisors, mu l * (A (d/l) e * Sym.coeff 2 (n/l)) := by
  apply triple_induct (fun d e n => left d e n = right d e n) _ _ d e n hd he hn
  · intro p i j k
    rw [left_pow,right_pow]
  intro v w t x y z h h₁ h₂
  rw [left_mul h,right_mul h,h₁,h₂]
end
end GLPrime.Eisen.Higher.Voronoi
end

-- Vector.VSwap
section
namespace GLPrime.Eisen.Higher.Voronoi
open Complex Finset GLPrime.Eisen.Higher.Sym GLPrime.Eisen.Higher.Square
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {a b n : ℕ}
theorem quotient_ne (h : a ∈ n.divisors) : n / a ≠ 0 := by
  have h' := Nat.mem_divisors.mp h
  exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h'.2) h'.1)
    (Nat.pos_of_mem_divisors h)).ne'
theorem quotient_dvd (ha : a ∈ n.divisors) : b ∣ n/a ↔ a*b ∣ n := by
  rw [← Nat.mul_dvd_mul_iff_left (Nat.pos_of_mem_divisors ha),
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
theorem widen (ha : a ∈ n.divisors) (f : ℕ → ℂ) :
    (∑ b ∈ (n/a).divisors, f b) =
      ∑ b ∈ n.divisors, if a*b ∣ n then f b else 0 := by
  rw [← sum_filter]
  congr 1
  ext b
  rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors,quotient_dvd ha,
    and_iff_left (quotient_ne ha),and_iff_left (Nat.mem_divisors.mp ha).2]
  exact ⟨fun h => ⟨(dvd_mul_left b a).trans h,h⟩,fun h => h.2⟩
theorem swap {n : ℕ} (f : ℕ → ℕ → ℂ) :
    (∑ a ∈ n.divisors, ∑ b ∈ (n/a).divisors, f a b) =
      ∑ b ∈ n.divisors, ∑ a ∈ (n/b).divisors, f a b := by
  trans ∑ a ∈ n.divisors, ∑ b ∈ n.divisors, if a*b ∣ n then f a b else 0
  · exact sum_congr rfl fun a ha => widen ha _
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [widen hb (fun a => f a b)]
  exact sum_congr rfl fun a _ => by rw [mul_comm a b]
end
end GLPrime.Eisen.Higher.Voronoi
end

end Ogp01AnglesTypicalProof
