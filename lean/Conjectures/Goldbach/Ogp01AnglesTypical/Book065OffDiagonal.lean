import Conjectures.Goldbach.Ogp01AnglesTypical.Book008PrimeMass
import Conjectures.Goldbach.Ogp01AnglesTypical.Book020Arch
import Conjectures.Goldbach.Ogp01AnglesTypical.Book055Vector
import Conjectures.Goldbach.Ogp01AnglesTypical.Book058Frequency
import Conjectures.Goldbach.Ogp01AnglesTypical.Book062Incline
import Conjectures.Goldbach.Ogp01AnglesTypical.Book064Coupled
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- OffDiagonal.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Quartic (tauD tauD_nn)
open Weyl (Controlled)
def meanAt (neg : Bool) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) (P : Row) (w w' : Choice) :=
  tally neg W θ P.e (leftIndex w w') (leftIndex w' w)
    (loc z i P w) (loc z i P w') (t+shift i P)
theorem aggregate_value (hw : Good 10 W) (neg : Bool) (z : ℝ)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) (h : P.Clean) :
    aggregate neg W z i θ t P =
    ∑ w ∈ choices P.d P.e, ∑ w' ∈ choices P.d P.e,
      coefficient θ P w w' * meanAt neg W z i θ t P w w' := by
  have he := clean_pos h.2.2.2.2
  have hh (w w' : Choice) := ((Ramified.summable hw neg θ he (leftIndex w w')
    (leftIndex w' w) (loc z i P w) (loc z i P w') (t+shift i P)).hasSum).mul_left
      (coefficient θ P w w')
  refine HasSum.tsum_eq ?_
  refine (hasSum_sum (s:=choices P.d P.e) fun w _ => hasSum_sum (s:=choices P.d P.e)
    fun w' _ => hh w w').congr_fun ?_
  intro v
  rw [column,ite_eq_left h]
  rfl
lemma idx_pos (hw : w ∈ choices d e) (hw' : w' ∈ choices d e) : 0 < leftIndex w w' :=
  mul_pos (Projection.front_pos hw) (Projection.back_pos hw')
theorem change (hw : Good 11 W) (neg : Bool) (z u : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : PartLevel) (δ : Divisor)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) (P : Row),
      ‖aggregate neg W z i θ (t+u) P - E u * aggregate neg W z i θ t P‖ ≤
        C * Real.exp (Paired.rate*t) * saving i * margin P := by
  obtain ⟨B,hB⟩ := Weyl.controlled (by norm_num : (0:ℝ)<1/10000)
  obtain ⟨A,hA,h⟩ := Ramified.estimate (Λ:=Λ) hw neg u
  have h₀ := B_nn hB
  refine ⟨B^17 * A * Real.exp (allowance z),by positivity,?_⟩
  intro i δ θ t P
  by_cases hc : P.Clean
  case neg =>
    have hf := saving_nn i
    have hm := margin_nn P
    simp only [aggregate,column,hc,ite_false,tsum_zero,mul_zero,sub_zero,norm_zero]
    positivity
  rw [aggregate_value hw.lower neg z θ _ hc,aggregate_value hw.lower neg z θ _ hc]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (absorb θ hB hc i (D:=A*Real.exp (Paired.rate*t+allowance z))
    (by positivity) _ ?_).trans_eq ?_
  · intro w h₁ w' h₂
    have hh := h i δ θ _ _ _ (clean_pos hc.2.2.2.2) (idx_pos h₁ h₂) (idx_pos h₂ h₁)
      (loc z i P w) (loc z i P w') (t+shift i P)
    rw [mul_left_comm (E u),← mul_sub,norm_mul,meanAt,meanAt,add_right_comm t u]
    refine mul_le_mul_of_nonneg_left (hh.trans ?_) (norm_nonneg _)
    rw [mul_assoc,← Real.exp_add,← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent hc h₁ h₂ i z t)) hA
  rw [Real.exp_add]
  ring
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- OffDiagonal.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.OffDiagonal
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex orbit separation sector)
open Ramified (mainTerm tally)
open Paired (PartLevel Divisor level)
open Weyl (Point Face Indices E)
open GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {neg : Bool} {W : Test} {w w' : Choice}
variable {P : Row}
open Quartic (tauD tauD_nn)
open Weyl (Controlled)
theorem estimate (hw : Good 11 W) (neg : Bool) (z u : ℝ) :
    Paired.Estimate neg W z u := by
  obtain ⟨C,hC,h⟩ := change (Λ:=Λ) hw neg z u
  have hm : 0 ≤ ∑' P, margin P := tsum_nonneg margin_nn
  refine ⟨C * (∑' P, margin P),1/40,by positivity,by norm_num,?_⟩
  intro i δ θ t
  have hs (t : ℝ) := aggregate_sum hw.lower neg z i θ t
  have hh := (hs (t+u)).sub ((hs t).mul_left (E u))
  rw [Paired.shiftErr,← hh.tsum_eq]
  refine (tsum_of_norm_bounded (margin_sum.hasSum.mul_left _) (h i δ θ t)).trans_eq ?_
  rw [saving]
  ring
theorem reduction : Paired.Reduction (Λ:=Λ) := Paired.reduce estimate
theorem expansion : Weyl.Expansion (Paired.smoothed (Λ:=Λ)) :=
  Paired.two_terms reduction
end GLPrime.Eisen.Higher.OffDiagonal
end
end

-- Crossing.Turn
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {c b a : ℕ} {neg : Bool}
open Residual (Exact smooth_ne smooth_unit)
open Paired (PartLevel badgeAt chosen weightedEntry admissible_member flipped_cell pick pick_spec exchangeAt)
open Oriented (Mode flipGap)
open Incline (orient reverseSign)
variable {i₀ : PartLevel}
omit [NeZero f] in
lemma phase_turn (hρ : Mark ρ) (hf : f ∣ base)
    (hi : Exact (gap (polarity o) m n) i₀) (hj : j ∈ (gap (polarity o) m n/i₀.val).divisors)
    (b c d : ℕ) :
    ticket ρ o (b,c,d,j,m,n) =
      label ρ o i₀ * post ρ o (c,b,d,gap (polarity o) m n/i₀.val/j,m,n) *
        direction ρ o m n := by
  cases o with
  | none =>
    simp only [ticket,across,post,extra,sealAt,along,patch,direction,Option.isSome_none,
      Bool.false_eq_true,ite_false,Paired.badge,label,badgeAt,polarity,Option.getD_none] at *
    rw [Paired.value_ram _ _ _ (NeZero.ne _),Paired.ram_supported _ hi]
    ring
  | some z =>
    simp only [ticket,across,post,extra,sealAt,along,patch,direction,Option.isSome_some,
      ite_true,label,polarity,Option.getD_some] at *
    have hl : f ∣ level := hf.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    have he := hρ.twirl (q:=level) hl hi.2 i₀.val
    rw [Nat.mul_div_cancel' hi.1] at he
    have hu := hρ.square ((ZMod.isUnit_iff_coprime _ _).mpr ((admissible_member hi hj).2.of_dvd_right hf))
    have hk : ρ (↑(gap z m n/i₀.val)) = ρ j * ρ (↑(gap z m n/i₀.val/j)) := by
      rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hj)]
    rw [hρ.spin hl,he,hk,Nat.cast_mul,Nat.cast_mul,map_mul,map_mul]
    linear_combination (ρ d * ρ (↑(gap z m n/i₀.val/j)) * reverseSign ρ z m n *
      crest ρ false level i₀.val 0) * hu
omit [NeZero f] in
lemma on_divisors (hρ : Mark ρ) (hf : f ∣ base)
    (hi : Exact (gap (polarity o) m n) i₀) (hj : j ∈ (gap (polarity o) m n/i₀.val).divisors)
    (W : Joint) (x u : ℝ) (b c d : ℕ) :
    piece ρ o W x u i₀ (b,c,d,j,m,n) =
      label ρ o i₀ * (post ρ o (c,b,d,gap (polarity o) m n/i₀.val/j,m,n) *
        weightedEntry (polarity o) (flipGap (mode ρ o) W) x (x-u-Real.log i₀.val)
          (c,b,d,gap (polarity o) m n/i₀.val/j,m,n)) := by
  let k := gap (polarity o) m n/i₀.val/j
  obtain ⟨ha,hb⟩ := admissible_member hi hj
  obtain ⟨hc,hd⟩ := admissible_member hi (complement_mem hj)
  have hu : valid (Weyl.key (b,c,d,j,m,n)) ↔ valid (Weyl.key (c,b,d,k,m,n)) := by
    dsimp [k]
    simp only [valid,Weyl.key,Nat.coprime_mul_iff_left]
    tauto
  simp only [piece,tail,ite_eq_left hi,bundle,mark,weightedEntry,off,ite_eq_left ha,Weyl.entry,
    ite_eq_left (show gap (polarity o) m n/i₀.val/j ≠ 0 ∧
      gap (polarity o) m n/i₀.val/j ∣ gap (polarity o) m n from
      ⟨(Nat.pos_of_mem_divisors hc).ne',Nat.dvd_of_mem_divisors hc⟩)]
  by_cases hv : valid (Weyl.key (b,c,d,j,m,n))
  · rw [ite_eq_left hv,ite_eq_left (hu.mp hv),amp_comm c b]
    by_cases hz : m=0 ∨ n=0
    · simp [amp_zero hz]
    rw [flip_cell ρ o (not_or.mp hz).1 (not_or.mp hz).2,
      flipped_cell hi hj (not_or.mp hz).1 (not_or.mp hz).2,phase_turn hρ hf hi hj]
    ring
  rw [ite_eq_right hv,ite_eq_right (mt hu.mpr hv),zero_mul,mul_zero,mul_zero]
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Switch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {c b a : ℕ} {neg : Bool}
open Residual (Exact smooth_ne smooth_unit)
open Paired (PartLevel badgeAt chosen weightedEntry admissible_member flipped_cell pick pick_spec exchangeAt)
open Oriented (Mode flipGap)
open Incline (orient reverseSign)
variable {i₀ : PartLevel}
omit [NeZero f] in
lemma flip_weight (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (x u : ℝ)
    (b c d j m n : ℕ) :
    weightedEntry (polarity o) (flipGap (mode ρ o) W) x u (b,c,d,j,m,n) =
      direction ρ o m n * weightedEntry (polarity o) (complementary (polarity o) W)
        x u (b,c,d,j,m,n) := by
  by_cases hz : m=0 ∨ n=0
  · simp [weightedEntry,Weyl.entry,amp_zero hz]
  simp only [weightedEntry,Weyl.entry,flip_cell _ _ (not_or.mp hz).1 (not_or.mp hz).2]
  split_ifs <;> ring
omit [NeZero f] in
lemma flip_valid (ρ : DirichletCharacter ℂ f) (hw : Valid (polarity o) W) :
    Valid (polarity o) (flipGap (mode ρ o) W) := by
  intro x t
  refine (Paired.complementary_valid hw x t).norm.of_norm_bounded ?_
  rintro ⟨b,c,d,j,m,n⟩
  simp only [Weyl.entry,cellAt,flipGap,mode]
  split <;> simp [Oriented.gate_norm]
omit [NeZero f] in
lemma off_divisors (ρ : DirichletCharacter ℂ f) (hi : Exact (gap (polarity o) m n) i₀)
    (hj : j ∉ (gap (polarity o) m n/i₀.val).divisors) (W : Joint) (x u : ℝ) (b c d : ℕ) :
    piece ρ o W x u i₀ (b,c,d,j,m,n) = 0 ∧
      weightedEntry (polarity o) (flipGap (mode ρ o) W) x (x-u-Real.log i₀.val) (b,c,d,j,m,n) = 0 := by
  rw [flip_weight,(Paired.off_divisors hi hj W x u b c d).2,mul_zero]
  refine ⟨?_,rfl⟩
  by_cases hv : valid (Weyl.key (b,c,d,j,m,n))
  · have hc : j.Coprime base := hv.2.of_dvd_left
      ((dvd_mul_left j d).trans (dvd_mul_left _ b))
    have hn : j ∉ (gap (polarity o) m n).divisors := fun h => hj (Paired.lifting hi h hc)
    simp [piece,bundle,off,hn]
  simp [piece,bundle,mark,hv]
omit [NeZero f] in
theorem other_way (hρ : Mark ρ) (hf : f ∣ base) (o : Side) (W : Joint) (x u : ℝ)
    (i₀ : PartLevel) (p : Point) :
    piece ρ o W x u i₀ (exchangeAt (polarity o) i₀ p) = label ρ o i₀ *
      (if chosen (polarity o) i₀ p then post ρ o p *
        weightedEntry (polarity o) (flipGap (mode ρ o) W) x (x-u-Real.log i₀.val) p else 0) := by
  obtain ⟨b,c,d,j,m,n⟩ := p
  rw [show exchangeAt (polarity o) i₀ (b,c,d,j,m,n) =
    Paired.flip (polarity o) i₀ (b,c,d,j,m,n) from rfl]
  simp only [Paired.flip]
  by_cases hi : Exact (gap (polarity o) m n) i₀
  · rw [ite_eq_left (show chosen (polarity o) i₀ (b,c,d,j,m,n) from hi)]
    by_cases hj : j ∈ (gap (polarity o) m n/i₀.val).divisors
    · rw [ite_eq_left hj,on_divisors hρ hf hi (complement_mem hj),complement_twice hj]
    have h := off_divisors ρ hi hj W x u b c d
    rw [ite_eq_right hj,h.1,h.2,mul_zero,mul_zero]
  split <;> simp [chosen,piece,hi,tail]
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Mean
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {c b a : ℕ} {neg : Bool}
open Residual (Exact smooth_ne smooth_unit)
open Paired (PartLevel badgeAt chosen weightedEntry admissible_member flipped_cell pick pick_spec exchangeAt)
open Oriented (Mode flipGap)
open Incline (orient reverseSign)
variable {i₀ : PartLevel}
open Paired (Divisor modulus signedMean sign color modulus_cop color_sum exact_sum signed_bound
  fee fee_nn)
open Quartic.Select (mu)
variable {θ : DirichletCharacter ℂ q} {C ε : ℝ}
def tagged (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (x t : ℝ)
    (θ : DirichletCharacter ℂ q) (p : Point) :=
  color θ (tail p) * (post ρ o p * weightedEntry (polarity o) W x t p)
def trace (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (x t : ℝ)
    (θ : DirichletCharacter ℂ q) :=
  ∑' p, tagged ρ o W x t θ p
omit [NeZero f] in
lemma tagged_sum [NeZero q] (hw : Valid (polarity o) W) (ρ : DirichletCharacter ℂ f)
    (x t : ℝ) (θ : DirichletCharacter ℂ q) :
    Summable (tagged ρ o W x t θ) := by
  have hs := Paired.tagged_sum hw x t θ
  refine hs.norm.of_norm_bounded fun p => ?_
  rw [tagged,mul_left_comm,← show Paired.tagged (polarity o) W x t θ p =
    color θ (tail p) * weightedEntry (polarity o) W x t p from rfl,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (post_bound _ _ _)
def combine (ρ : DirichletCharacter ℂ f) (o : Side) (i : PartLevel)
    (J : ∀ e : Divisor, DirichletCharacter ℂ (Paired.modulus i e) → ℂ) :=
  label ρ o i * ∑ e : Divisor, mu e.val * signedMean (polarity o) (Paired.modulus i e) (J e)
omit [NeZero f] in
theorem combine_entry (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (x t : ℝ)
    (i : PartLevel) (p : Point) :
    combine ρ o i (fun _ χ => tagged ρ o W x t χ p) =
      label ρ o i * (if chosen (polarity o) i p then
        post ρ o p * weightedEntry (polarity o) W x t p else 0) := by
  obtain ⟨b,c,d,j,m,n⟩ := p
  by_cases hm : m.Coprime base
  · have he (e : Divisor) :
        signedMean (polarity o) (Paired.modulus i e) (fun χ => tagged ρ o W x t χ (b,c,d,j,m,n)) =
          (if i.val*e.val ∣ gap (polarity o) m n then (1:ℂ) else 0) *
            (post ρ o (b,c,d,j,m,n) * weightedEntry (polarity o) W x t (b,c,d,j,m,n)) := by
      have hs := color_sum (polarity o) (modulus_cop i e hm) n
      simp only [tagged,tail,signedMean]
      simp_rw [← mul_assoc (sign _ _),← sum_mul,← mul_assoc ((_:ℕ):ℂ)⁻¹]
      rw [hs]
      rfl
    simp only [combine,he,← mul_assoc,← sum_mul,chosen,tail]
    have hh := exact_sum i (gap (polarity o) m n)
    rw [← sum_attach] at hh
    change _ = ∑ e : Divisor, mu e.val * (if i.val*e.val ∣ gap (polarity o) m n then (1:ℂ) else 0) at hh
    rw [← hh]
    by_cases hg : Exact (gap (polarity o) m n) i <;> simp [hg,mul_assoc]
  have ha : active d m = 0 := ite_eq_right (fun h => hm (h.of_dvd_left (dvd_mul_left _ _)))
  have hz : weightedEntry (polarity o) W x t (b,c,d,j,m,n) = 0 := by
    simp [weightedEntry,Weyl.entry,amp,Weyl.coeff,ha]
  simp [combine,signedMean,tagged,hz]
omit [NeZero f] in
theorem combine_sum (hw : Valid (polarity o) W) (ρ : DirichletCharacter ℂ f)
    (x t : ℝ) (i : PartLevel) :
    HasSum (fun p => combine ρ o i (fun _ χ => tagged ρ o W x t χ p))
      (combine ρ o i (fun _ χ => trace ρ o W x t χ)) := by
  unfold combine signedMean
  exact (hasSum_sum fun e _ => ((hasSum_sum fun χ _ =>
    (tagged_sum hw ρ x t χ).hasSum.mul_left (sign (polarity o) χ)).mul_left
      (((Paired.modulus i e).totient:ℂ)⁻¹)).mul_left (mu e.val)).mul_left (label ρ o i)
theorem combine_bound {J : ∀ e : Divisor, DirichletCharacter ℂ (Paired.modulus i₀ e) → ℂ}
    (ρ : DirichletCharacter ℂ f) (o : Side) (h : ∀ e χ, ‖J e χ‖ ≤ C) :
    ‖combine ρ o i₀ J‖ ≤ fee * C := by
  rw [combine,Paired.fee,mul_assoc,norm_mul]
  apply mul_le_mul (label_bound _ _ _) _ (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ C ?_).trans_eq
    (by rw [card_univ,nsmul_eq_mul]))
  intro e _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Quartic.Select.mu_small _)).trans
    (signed_bound _ (h e))
end GLPrime.Eisen.Higher.Crossing
end
end

-- Crossing.Aggregate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Crossing
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open Voronoi hiding layer
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {f v K h g l i D B : ℕ} {ρ : DirichletCharacter ℂ f}
open Weyl
open Paired (level valid tail prime_to)
variable {x y t u : ℝ} {F : Face} {W : Joint}
open Incline (Mark crest directCell direct backCell back separated crest_bound)
variable {o : Side} [NeZero f]
variable {c b a : ℕ} {neg : Bool}
open Residual (Exact smooth_ne smooth_unit)
open Paired (PartLevel badgeAt chosen weightedEntry admissible_member flipped_cell pick pick_spec exchangeAt)
open Oriented (Mode flipGap)
open Incline (orient reverseSign)
variable {i₀ : PartLevel}
open Paired (Divisor modulus signedMean sign color modulus_cop color_sum exact_sum signed_bound
  fee fee_nn)
open Quartic.Select (mu)
variable {θ : DirichletCharacter ℂ q} {C ε : ℝ}
def marked (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (i : PartLevel) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) :=
  trace ρ o (flipGap (mode ρ o) W) (3*t) (t+Real.log level-Real.log i.val) χ
def composite (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) (t : ℝ) (i : PartLevel) :=
  combine ρ o i (fun _ χ => marked ρ o W i χ t)
theorem aggregate (hρ : Mark ρ) (hf : f ∣ base) (hw : Valid (polarity o) W) (t : ℝ) :
    HasSum (composite ρ o W t) (remainder ρ o W (3*t) (2*t)) := by
  refine (pieces hw (3*t) (2*t)).congr_fun fun i => ?_
  rw [← (exchangeAt (polarity o) i).tsum_eq]
  unfold composite marked
  rw [← (combine_sum (flip_valid ρ hw) ρ (3*t) (t+Real.log level-Real.log i.val) i).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [combine_entry,other_way hρ hf,show 3*t-(2*t-Real.log level)=t+Real.log level by ring]
def Estimate (ρ : DirichletCharacter ℂ f) (o : Side) (W : Joint) :=
  ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ i : PartLevel, ∀ e : Divisor,
    ∀ χ : DirichletCharacter ℂ (Paired.modulus i e), ∀ t : ℝ,
      ‖marked ρ o W i χ t‖ ≤ C * Real.exp (Paired.rate*t) * Residual.fade ε i.val
theorem from_estimate (hρ : Mark ρ) (hf : f ∣ base) (hw : Valid (polarity o) W)
    (h : Estimate ρ o W) : Paired.slow (fun t => remainder ρ o W (3*t) (2*t)) := by
  obtain ⟨C,ε,hC,hε,h⟩ := h
  let d (i : PartLevel) := Residual.fade ε i.val
  have hd : Summable d := Residual.smooth_sum level hε
  have hu : 0 ≤ ∑' i, d i := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨fee*C * ∑' i, d i,mul_nonneg (mul_nonneg fee_nn hC) hu,fun t => ?_⟩
  dsimp only
  rw [← (aggregate hρ hf hw t).tsum_eq,mul_right_comm]
  refine tsum_of_norm_bounded (hd.hasSum.mul_left _) fun i => ?_
  refine (combine_bound ρ o (fun e χ => h i e χ t)).trans_eq ?_
  simp only [d,mul_assoc]
theorem reduce (hρ : Mark ρ) (hf : f ∣ base)
    (h : ∀ {W : Joint}, GapAnalysis.Good 11 W → ∀ o, Estimate ρ o W) : Reduction ρ :=
  fun hw o => from_estimate hρ hf (hw.fast.valid _) (h hw o)
end GLPrime.Eisen.Higher.Crossing
end
end

-- Tilt.Column
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Tilt
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex)
open Parallel (orbit separation sector)
open Coupled (mainTerm tally)
open Paired (PartLevel Divisor level valid)
open Weyl (Point Face Indices E Regular levelArg lengthAt entry)
open GapAnalysis
open Incline (Mark)
open Crossing (Side polarity post along extra)
open Oriented (flipGap)
open OffDiagonal (Row basic fee coefficient position balance loc shift arg scale clean_pos
  clean_iff normalization row_pos factor_eq)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {ρ : DirichletCharacter ℂ f} {o : Side} {W : Test} {w w' : Choice} {P : Row}
def tint (ρ : DirichletCharacter ℂ f) (o : Side) (P : Row) (w : Choice) :=
  extra ρ o P.c P.d (P.a*P.e) * Crossing.across ρ o (stretch P.d P.e w)
def tinted (ρ : DirichletCharacter ℂ f) (o : Side)
    (θ : DirichletCharacter ℂ M) (P : Row) (w w' : Choice) :=
  tint ρ o P w' * coefficient θ P w w'
lemma tinted_le (ρ : DirichletCharacter ℂ f) (o : Side) (θ : DirichletCharacter ℂ M)
    (P : Row) (w w' : Choice) : ‖tinted ρ o θ P w w'‖ ≤ ‖coefficient θ P w w'‖ := by
  rw [tinted,norm_mul,tint,Crossing.extra,norm_mul,norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (mul_le_of_le_one_right (by positivity) (Crossing.across_bound ..)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Crossing.along_bound ..)).trans
      (Crossing.across_bound ..))
def piece (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) (P : Row) (w w' : Choice) (v : ℕ) :=
  tinted ρ o θ P w w' * mainTerm ρ o W θ P.e (leftIndex w w') (leftIndex w' w)
    (loc z i P w) (loc z i P w') (t+shift i P) v
def column (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) (P : Row) (v : ℕ) :=
  if P.Clean then
    ∑ w ∈ choices P.d P.e, ∑ w' ∈ choices P.d P.e, piece ρ o W z i θ t P w w' v
  else 0
lemma zero (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (z : ℝ) (i : PartLevel) (θ : DirichletCharacter ℂ M)
    (t : ℝ) (P : Row) (v : ℕ) (h : ¬(P.Clean ∧ v.Coprime base)) :
    column ρ o W z i θ t P v = 0 := by
  by_cases hc : P.Clean
  · have hv : ¬v.Coprime base := fun he => h ⟨hc,he⟩
    simp [column,hc,piece,mainTerm,Ramified.clean,hv]
  simp [column,hc]
lemma split_extra (ρ : DirichletCharacter ℂ f) (o : Side) (P : Row) (v : ℕ) :
    extra ρ o P.c P.d (P.a*(v*P.e)) =
      extra ρ o P.c P.d (P.a*P.e) * along ρ o v := by
  cases o <;> simp [Crossing.extra,along] <;> ring
end GLPrime.Eisen.Higher.Tilt
end
end

-- Tilt.Sector
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Tilt
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex)
open Parallel (orbit separation sector)
open Coupled (mainTerm tally)
open Paired (PartLevel Divisor level valid)
open Weyl (Point Face Indices E Regular levelArg lengthAt entry)
open GapAnalysis
open Incline (Mark)
open Crossing (Side polarity post along extra)
open Oriented (flipGap)
open OffDiagonal (Row basic fee coefficient position balance loc shift arg scale clean_pos
  clean_iff normalization row_pos factor_eq)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {ρ : DirichletCharacter ℂ f} {o : Side} {W : Test} {w w' : Choice} {P : Row}
def kernel (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test)
    (t : ℝ) (i : PartLevel) (P : Row) (v : ℕ) :=
  flipGap (Crossing.mode ρ o) W
    (Weyl.levelArg (t+Real.log level-Real.log i.val) P.b P.c P.d (P.a*(v*P.e)))
lemma match_product (h : P.Clean) (hv : v.Coprime base)
    (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) (w w' : Choice) (γ : DirichletCharacter ℂ v) :
    Parallel.product ρ o θ γ P.d P.e (position z t P) w w' (kernel ρ o W t i P v) =
      (pairValue θ P.d P.e w w' * Crossing.across ρ o (stretch P.d P.e w')) *
        (Quadrature.pick (polarity o) (leftIndex w w') (leftIndex w' w) γ *
          Coupled.full ρ o W θ (loc z i P w) (loc z i P w') (t+shift i P) γ) := by
  rw [Parallel.product,position,OffDiagonal.scale,OffDiagonal.scale,kernel,
    OffDiagonal.arg h hv,mul_assoc,Coupled.full]
lemma sector_value (h : P.Clean) (hv : v.Coprime base)
    (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) :
    extra ρ o P.c P.d (P.a*(v*P.e)) *
      (basic P * (↑(P.a*(v*P.e)):ℂ)⁻¹ * (↑(v*P.e).totient:ℂ)⁻¹ *
        sector ρ o θ P.d v P.e (position z t P) (kernel ρ o W t i P v)) =
    column ρ o W z i θ t P v := by
  simp only [sector,Parallel.spectral,match_product h hv,column,ite_eq_left h]
  rw [← mul_sum,← mul_assoc _ (v:ℂ),← balance h hv,sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_congr rfl fun w' _ => ?_
  rw [← mul_sum,piece,tinted,tint,coefficient,mainTerm,Ramified.clean,ite_eq_left hv,one_mul,
    ← mul_sum,split_extra]
  ring
end GLPrime.Eisen.Higher.Tilt
end
end

-- Tilt.Slice
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Tilt
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex)
open Parallel (orbit separation sector)
open Coupled (mainTerm tally)
open Paired (PartLevel Divisor level valid)
open Weyl (Point Face Indices E Regular levelArg lengthAt entry)
open GapAnalysis
open Incline (Mark)
open Crossing (Side polarity post along extra)
open Oriented (flipGap)
open OffDiagonal (Row basic fee coefficient position balance loc shift arg scale clean_pos
  clean_iff normalization row_pos factor_eq)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {ρ : DirichletCharacter ℂ f} {o : Side} {W : Test} {w w' : Choice} {P : Row}
def slice (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (θ : DirichletCharacter ℂ M)
    (x t : ℝ) (b c d j : ℕ) :=
  if valid (c,b*(d*j)) then
    extra ρ o c d j * (normalization b c d j * ∑ a ∈ j.divisors,
      orbit ρ o θ d (j/a) (lengthAt x b c) (W (levelArg t b c d j)))
  else 0
theorem slice_sum [NeZero M] (hw : Weyl.Valid (polarity o) W) (θ : DirichletCharacter ℂ M)
    (x t : ℝ) (b c d j : ℕ) :
    HasSum (fun p : Indices => Crossing.tagged ρ o W x t θ (b,c,d,j,p)) (slice ρ o W θ x t b c d j) := by
  by_cases hc : valid (c,b*(d*j))
  case neg =>
    simp only [Crossing.tagged,Paired.weightedEntry,Weyl.key,hc,ite_false,mul_zero,slice,hasSum_zero]
  obtain ⟨hd,hj,_,_⟩ := row_pos hc
  have : NeZero j := ⟨hj⟩
  have h := hasSum_sum (s:=j.divisors) fun a ha =>
    Parallel.orbit_sum (hw.admissible (levelArg t b c d j)) hd (quotient_ne ha)
      ρ o θ (lengthAt x b c)
  rw [slice,ite_eq_left hc]
  refine ((h.mul_left (normalization b c d j)).mul_left (extra ρ o c d j)).congr_fun ?_
  rintro ⟨m,n⟩
  simp only [Crossing.tagged,Paired.weightedEntry,Weyl.key,hc,ite_true,Paired.tail,Crossing.post,
    Parallel.term,← mul_sum,ram_sum,Weyl.divides,Weyl.entry,hj,ne_eq,not_false_eq_true,true_and]
  split
  · have h₀ : (j:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    simp only [normalization,Weyl.amp,Weyl.score,Weyl.cellAt,Weyl.height]
    field_simp
    <;> ring
  simp
end GLPrime.Eisen.Higher.Tilt
end
end

-- Tilt.Decompose
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Tilt
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex)
open Parallel (orbit separation sector)
open Coupled (mainTerm tally)
open Paired (PartLevel Divisor level valid)
open Weyl (Point Face Indices E Regular levelArg lengthAt entry)
open GapAnalysis
open Incline (Mark)
open Crossing (Side polarity post along extra)
open Oriented (flipGap)
open OffDiagonal (Row basic fee coefficient position balance loc shift arg scale clean_pos
  clean_iff normalization row_pos factor_eq)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {ρ : DirichletCharacter ℂ f} {o : Side} {W : Test} {w w' : Choice} {P : Row}
lemma unpack (h : valid (P.c,P.b*(P.d*j))) (hj : j=P.a*(v*P.e))
    (hq : q=v*P.e) (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) :
    extra ρ o P.c P.d j * (normalization P.b P.c P.d j * ((q.totient:ℂ)⁻¹ *
      sector ρ o θ P.d v P.e (lengthAt (3*t-z) P.b P.c)
        (flipGap (Crossing.mode ρ o) W
          (levelArg (t+Real.log level-Real.log i.val) P.b P.c P.d j)))) =
      column ρ o W z i θ t P v := by
  subst j q
  obtain ⟨hc,hv⟩ := (clean_iff _ _).mp h
  rw [← mul_assoc (normalization _ _ _ _)]
  exact sector_value hc hv ρ o W z i θ t
theorem decompose [NeZero f] (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 10 W) (o : Side) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) (b c d j : ℕ) :
    slice ρ o (flipGap (Crossing.mode ρ o) W) θ (3*t-z) (t+Real.log level-Real.log i.val) b c d j =
      ∑ a ∈ j.divisors, ∑ v ∈ (j/a).divisors,
        column ρ o W z i θ t ⟨b,c,d,a,j/a/v⟩ v := by
  by_cases h : valid (c,b*(d*j))
  case neg =>
    rw [slice,ite_eq_right h]
    symm
    refine sum_eq_zero fun a ha => sum_eq_zero fun v hv => zero _ _ _ _ _ _ _ _ _ ?_
    rw [← clean_iff]
    exact fun hx => h (by rw [factor_eq ha hv];exact hx)
  obtain ⟨hd,hj,hc,_⟩ := row_pos h
  rw [slice,ite_eq_left h,mul_sum,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [Parallel.projection hρ hf hw hd (quotient_ne ha) hc,Parallel.separation,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  exact unpack (P:=⟨b,c,d,a,j/a/v⟩) h (factor_eq ha hv)
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hv)).symm ρ o W z i θ t
end GLPrime.Eisen.Higher.Tilt
end
end

-- Tilt.Fibre
section
namespace GLPrime.BaseTiltFibre
alias tsum_subtypeBase := tsum_subtype
end GLPrime.BaseTiltFibre
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Tilt
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex)
open Parallel (orbit separation sector)
open Coupled (mainTerm tally)
open Paired (PartLevel Divisor level valid)
open Weyl (Point Face Indices E Regular levelArg lengthAt entry)
open GapAnalysis
open Incline (Mark)
open Crossing (Side polarity post along extra)
open Oriented (flipGap)
open OffDiagonal (Row basic fee coefficient position balance loc shift arg scale clean_pos
  clean_iff normalization row_pos factor_eq)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {ρ : DirichletCharacter ℂ f} {o : Side} {W : Test} {w w' : Choice} {P : Row}
open OffDiagonal (Four fixed fibre divPairs toPair pair_inj join_pair supported)
def evaluated (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test)
    (z : ℝ) (i : PartLevel) (θ : DirichletCharacter ℂ M) (t : ℝ) :=
  Crossing.trace ρ o (flipGap (Crossing.mode ρ o) W) (3*t-z)
    (t+Real.log level-Real.log i.val) θ
def sliced (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) : Four → ℂ
  | (b,c,d,j) => slice ρ o (flipGap (Crossing.mode ρ o) W) θ
      (3*t-z) (t+Real.log level-Real.log i.val) b c d j
theorem original [NeZero M] (hw : Good 10 W) (ρ : DirichletCharacter ℂ f) (o : Side) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) :
    HasSum (sliced ρ o W z i θ t) (evaluated ρ o W z i θ t) := by
  have h := Crossing.flip_valid ρ (hw.fast.valid (polarity o))
  let g := Crossing.tagged ρ o (flipGap (Crossing.mode ρ o) W) (3*t-z) (t+Real.log level-Real.log i.val) θ
  have hs : Summable g := Crossing.tagged_sum h ρ _ _ _
  refine (hs.hasSum.tsum_fiberwise fixed).congr_fun ?_
  rintro ⟨b,c,d,j⟩
  rw [sliced,← (slice_sum (ρ:=ρ) h θ _ _ b c d j).tsum_eq]
  exact (fibre b c d j).tsum_eq (fun x => g x.val)
def family (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) :=
  Function.uncurry (column ρ o W z i θ t)
theorem on_fibre [NeZero f] (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 10 W) (o : Side) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) (b c d j : ℕ) :
    (∑' p : OffDiagonal.join ⁻¹' {(b,c,d,j)}, family ρ o W z i θ t p.val) =
      sliced ρ o W z i θ t (b,c,d,j) := by
  rw [GLPrime.BaseTiltFibre.tsum_subtypeBase,tsum_eq_sum (s:=(divPairs j).image (toPair b c d j))]
  · rw [sum_image (pair_inj ..).injOn,sliced,decompose hρ hf hw]
    simp only [divPairs, sum_sigma]
    refine sum_congr rfl fun a ha => sum_congr rfl fun v hv => ?_
    have h := join_pair b c d j (w:=⟨a,v⟩) (mem_sigma.mpr ⟨ha,hv⟩)
    rw [Set.indicator_of_mem (show toPair b c d j ⟨a,v⟩ ∈ OffDiagonal.join ⁻¹' {(b,c,d,j)} from h)]
    rfl
  rintro ⟨P,v⟩ hp
  rw [Set.indicator]
  split
  next h => exact zero _ _ _ _ _ _ _ _ _ (fun hc => hp (supported h hc))
  rfl
theorem sum_all [NeZero f] (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 10 W)
    (hs : Summable (family ρ o W z i θ t)) :
    HasSum (family ρ o W z i θ t) (evaluated ρ o W z i θ t) := by
  have hh : HasSum (sliced ρ o W z i θ t) (∑' p, family ρ o W z i θ t p) :=
    (hs.hasSum.tsum_fiberwise OffDiagonal.join).congr_fun fun ⟨b,c,d,j⟩ =>
      (on_fibre hρ hf hw o z i θ t b c d j).symm
  rw [← hh.unique (original hw ρ o z i θ t)]
  exact hs.hasSum
end GLPrime.Eisen.Higher.Tilt
end
end

-- Tilt.Absolute
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Tilt
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex)
open Parallel (orbit separation sector)
open Coupled (mainTerm tally)
open Paired (PartLevel Divisor level valid)
open Weyl (Point Face Indices E Regular levelArg lengthAt entry)
open GapAnalysis
open Incline (Mark)
open Crossing (Side polarity post along extra)
open Oriented (flipGap)
open OffDiagonal (Row basic fee coefficient position balance loc shift arg scale clean_pos
  clean_iff normalization row_pos factor_eq)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {ρ : DirichletCharacter ℂ f} {o : Side} {W : Test} {w w' : Choice} {P : Row}
open OffDiagonal (allowance loss direct_exponent exponent absorb idx_pos B_nn
  saving margin margin_nn saving_nn margin_sum)
theorem original_bound (hf : f ∣ base) (hw : Good 10 W) (o : Side)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e m n : ℕ, 0 < e → ∀ a b t : ℝ, ∀ v : ℕ,
      ‖mainTerm ρ o W θ e m n a b t v‖ ≤ C * Real.exp (8*t+a+b) * Weyl.fade 2 v := by
  obtain ⟨H,q,hH,hq,β,ψ,hs⟩ := Priced.synchronized hf ρ o θ
  have : NeZero H := ⟨hH.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨A,hA,h⟩ := Coupled.stitched_summary (Λ:=Λ) hw ρ o ψ
  have hp := (Sampling.costAt_sum q (by norm_num : (0:ℝ)<3/2)).hasSum
  have hn : 0 ≤ ∑' p : Sampling.PP q, Sampling.costAt (3/2) p :=
    tsum_nonneg (Sampling.costAt_nn _)
  refine ⟨A * (∑' p : Sampling.PP q, Sampling.costAt (3/2) p),by positivity,?_⟩
  intro e m n he a b t v
  rw [← (Coupled.restore_row hs hw e m n a b t v).tsum_eq,
    mul_right_comm A _ (Real.exp _),mul_assoc]
  exact tsum_of_norm_bounded ((hp.mul_right (Weyl.fade 2 v)).mul_left _)
    (fun p => h H β e m n he a b t p v)
theorem family_sum (hf : f ∣ base) (hw : Good 10 W) (o : Side) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) :
    Summable (family ρ o W z i θ t) := by
  obtain ⟨B,hB⟩ := Weyl.controlled (by norm_num : (0:ℝ)<1/10000)
  obtain ⟨C,hC,h⟩ := original_bound (ρ:=ρ) hf hw o θ
  have hs := margin_sum.mul_of_nonneg (Weyl.fade_sum (by norm_num : (1:ℝ)<2)) margin_nn
    (Weyl.fade_nn _)
  apply Summable.of_norm_bounded (hs.mul_left
    (B^17*saving i * (C*Real.exp (8*t+allowance z))))
  rintro ⟨P,v⟩
  have hv₀ := Weyl.fade_nn 2 v
  have h₀ := B_nn hB
  have h₁ := saving_nn i
  have h₂ := margin_nn P
  rw [family,Function.uncurry_apply_pair,column]
  split
  case isFalse => rw [norm_zero];exact mul_nonneg (by positivity) (mul_nonneg h₂ hv₀)
  next hc =>
    refine le_trans (absorb θ hB hc i (D:=C*Real.exp (8*t+allowance z)*Weyl.fade 2 v)
      (by positivity) (fun w w' => piece ρ o W z i θ t P w w' v) ?_) ?_
    case refine_2 => exact le_of_eq (by dsimp;ring)
    intro w hw w' hw'
    rw [piece,norm_mul]
    refine mul_le_mul (tinted_le ..) ?_ (norm_nonneg _) (norm_nonneg _)
    refine (h P.e _ _ (clean_pos hc.2.2.2.2) _ _ _ v).trans ?_
    rw [mul_right_comm _ (Weyl.fade _ _),mul_assoc C _ (Real.exp _),← Real.exp_add,← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (direct_exponent i P w w' z t)) hC) hv₀
def aggregate (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) (P : Row) :=
  ∑' v, column ρ o W z i θ t P v
theorem aggregate_sum [NeZero f] (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 10 W) (o : Side) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) :
    HasSum (aggregate ρ o W z i θ t) (evaluated ρ o W z i θ t) := by
  have hs := family_sum (ρ:=ρ) hf hw o z i θ t
  exact (sum_all hρ hf hw hs).prod_fiberwise (fun P => (hs.prod_factor P).hasSum)
end GLPrime.Eisen.Higher.Tilt
end
end

-- Tilt.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Tilt
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex)
open Parallel (orbit separation sector)
open Coupled (mainTerm tally)
open Paired (PartLevel Divisor level valid)
open Weyl (Point Face Indices E Regular levelArg lengthAt entry)
open GapAnalysis
open Incline (Mark)
open Crossing (Side polarity post along extra)
open Oriented (flipGap)
open OffDiagonal (Row basic fee coefficient position balance loc shift arg scale clean_pos
  clean_iff normalization row_pos factor_eq)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {ρ : DirichletCharacter ℂ f} {o : Side} {W : Test} {w w' : Choice} {P : Row}
open OffDiagonal (allowance loss direct_exponent exponent absorb idx_pos B_nn
  saving margin margin_nn saving_nn margin_sum)
def meanAt (ρ : DirichletCharacter ℂ f) (o : Side) (W : Test) (z : ℝ) (i : PartLevel)
    (θ : DirichletCharacter ℂ M) (t : ℝ) (P : Row) (w w' : Choice) :=
  tally ρ o W θ P.e (leftIndex w w') (leftIndex w' w)
    (loc z i P w) (loc z i P w') (t+shift i P)
theorem aggregate_value (hf : f ∣ base) (hw : Good 10 W) (ρ : DirichletCharacter ℂ f) (o : Side) (z : ℝ)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) (h : P.Clean) :
    aggregate ρ o W z i θ t P =
    ∑ w ∈ choices P.d P.e, ∑ w' ∈ choices P.d P.e,
      tinted ρ o θ P w w' * meanAt ρ o W z i θ t P w w' := by
  have he := clean_pos h.2.2.2.2
  have hh (w w' : Choice) := ((Coupled.summable hf hw ρ o θ he (leftIndex w w')
    (leftIndex w' w) (loc z i P w) (loc z i P w') (t+shift i P)).hasSum).mul_left
      (tinted ρ o θ P w w')
  refine HasSum.tsum_eq ?_
  refine (hasSum_sum (s:=choices P.d P.e) fun w _ => hasSum_sum (s:=choices P.d P.e)
    fun w' _ => hh w w').congr_fun ?_
  intro v
  rw [column,ite_eq_left h]
  rfl
theorem change (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 11 W) (o : Side) (z : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : PartLevel) (δ : Divisor)
    (θ : DirichletCharacter ℂ (Paired.modulus i δ)) (t : ℝ) (P : Row),
      ‖aggregate ρ o W z i θ t P‖ ≤
        C * Real.exp (Paired.rate*t) * saving i * margin P := by
  obtain ⟨B,hB⟩ := Weyl.controlled (by norm_num : (0:ℝ)<1/10000)
  obtain ⟨A,hA,h⟩ := Coupled.estimate hρ hf hw o
  have h₀ := B_nn hB
  refine ⟨B^17 * A * Real.exp (allowance z),by positivity,?_⟩
  intro i δ θ t P
  by_cases hc : P.Clean
  case neg =>
    have hh := saving_nn i
    have hm := margin_nn P
    simp only [aggregate,column,hc,ite_false,tsum_zero,norm_zero]
    positivity
  rw [aggregate_value hf hw.lower ρ o z θ _ hc]
  refine (absorb θ hB hc i (D:=A*Real.exp (Paired.rate*t+allowance z))
    (by positivity) _ ?_).trans_eq ?_
  · intro w h₁ w' h₂
    have hh := h i δ θ _ _ _ (clean_pos hc.2.2.2.2) (idx_pos h₁ h₂) (idx_pos h₂ h₁)
      (loc z i P w) (loc z i P w') (t+shift i P)
    rw [norm_mul,meanAt]
    refine mul_le_mul (tinted_le ..) (hh.trans ?_) (norm_nonneg _) (norm_nonneg _)
    rw [mul_assoc,← Real.exp_add,← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (exponent hc h₁ h₂ i z t)) hA
  rw [Real.exp_add]
  ring
end GLPrime.Eisen.Higher.Tilt
end
end

-- Tilt.Main
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Tilt
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex DirichletCharacter
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Voronoi
open Projection (choices Choice value pairValue stretch leftIndex)
open Parallel (orbit separation sector)
open Coupled (mainTerm tally)
open Paired (PartLevel Divisor level valid)
open Weyl (Point Face Indices E Regular levelArg lengthAt entry)
open GapAnalysis
open Incline (Mark)
open Crossing (Side polarity post along extra)
open Oriented (flipGap)
open OffDiagonal (Row basic fee coefficient position balance loc shift arg scale clean_pos
  clean_iff normalization row_pos factor_eq)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s η C D σ ε B : ℝ} {l d e j k f U V H R X Y v M K a b c : ℕ}
  {i : PartLevel} {δ : Divisor}
  {θ : DirichletCharacter ℂ (Paired.modulus i δ)}
  {ρ : DirichletCharacter ℂ f} {o : Side} {W : Test} {w w' : Choice} {P : Row}
open OffDiagonal (allowance loss direct_exponent exponent absorb idx_pos B_nn
  saving margin margin_nn saving_nn margin_sum)
variable [NeZero f]
theorem estimate (hρ : Mark ρ) (hf : f ∣ base) (hw : Good 11 W) (o : Side) :
    Crossing.Estimate ρ o W := by
  obtain ⟨C,hC,h⟩ := change hρ hf hw o 0
  have hm : 0 ≤ ∑' P, margin P := tsum_nonneg margin_nn
  refine ⟨C * (∑' P, margin P),1/40,by positivity,by norm_num,?_⟩
  intro i δ θ t
  have hh := aggregate_sum hρ hf hw.lower o 0 i θ t
  have he : Crossing.marked ρ o W i θ t = ∑' P, aggregate ρ o W 0 i θ t P := by
    rw [hh.tsum_eq,evaluated,sub_zero]
    rfl
  rw [he]
  refine (tsum_of_norm_bounded (margin_sum.hasSum.mul_left _) (h i δ θ t)).trans_eq ?_
  rw [saving]
  ring
theorem reduction (hρ : Mark ρ) (hf : f ∣ base) : Crossing.Reduction ρ :=
  Crossing.reduce hρ hf (estimate hρ hf)
theorem decay (hρ : Mark ρ) (hf : f ∣ base) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      ‖Crossing.smoothed ρ x‖ ≤ C * Real.exp (-(13/20)*x) :=
  Crossing.decay hρ hf (reduction hρ hf)
end GLPrime.Eisen.Higher.Tilt
end
end

-- SecondLog.Geometric
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
structure Euler (a : ℕ → ℂ) (A : ℝ) : Prop where
  lower : 1 ≤ A
  zero : a 0 = 0
  one : a 1 = 1
  mult : ∀ m n : ℕ, m.Coprime n → a (m*n) = a m*a n
  powers : ∀ p : ℕ, p.Prime → ∀ j : ℕ, ‖a (p^j)‖ ≤ A^j
  sparse : ∀ p : ℕ, p.Prime → (p:ℝ) < (4*A)^4 → ∀ j : ℕ, 0 < j → a (p^j) = 0
  converges : ∀ s : ℂ, 2 < s.re → LSeriesSummable a s
lemma Euler.pos (h : Euler a A) : 0 < A := zero_lt_one.trans_le h.lower
lemma Euler.prime (h : Euler a A) (hp : p.Prime) : ‖a p‖ ≤ A := by
  simpa using h.powers _ hp 1
def limit (A : ℝ) (p : ℕ) := min (1/4) (A*(p:ℝ)^(-(3/8:ℝ)))
lemma limit_nn (hA : 0 ≤ A) (p : ℕ) : 0 ≤ limit A p := by unfold limit;positivity
lemma limit_le (A : ℝ) (p : ℕ) : limit A p ≤ 1/4 := min_le_left _ _
lemma limit_lt (A : ℝ) (p : ℕ) : limit A p < 1 := lt_of_le_of_lt (limit_le A p) (by norm_num)
lemma Euler.bound (h : Euler a A) (hp : p.Prime) (hs : 3/8 < s.re) (j : ℕ) :
    ‖current a p j s‖ ≤ limit A p ^ j := by
  have hv := h.pos
  have hu : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hn := zero_lt_one.trans hu
  by_cases hh : (p:ℝ) < (4*A)^4
  · by_cases hj : j = 0
    · simp [current,hj,h.one]
    rw [current,LSeries.term_def₀ h.zero,h.sparse _ hp hh j (Nat.pos_of_ne_zero hj),
      zero_mul,norm_zero]
    exact pow_nonneg (limit_nn hv.le p) _
  have ht : A*(p:ℝ)^(-(3/8:ℝ)) ≤ 1/4 := by
    have h₀ : 4*A ≤ (p:ℝ)^(3/8:ℝ) := by
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
      rw [← Real.rpow_mul_natCast hn.le]
      refine (le_of_not_gt hh).trans ?_
      exact Real.self_le_rpow_of_one_le hu.le (by norm_num)
    rw [Real.rpow_neg hn.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [mul_comm,one_mul]
    exact h₀
  rw [current,LSeries.term_def₀ h.zero,norm_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast pow_pos hp.pos j),Complex.neg_re,
    Nat.cast_pow,← Real.rpow_natCast_mul hn.le,mul_comm (j:ℝ),
    Real.rpow_mul_natCast hn.le,limit,min_eq_right ht,mul_pow]
  exact mul_le_mul (h.powers _ hp _) (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)) _) (by positivity) (by positivity)
lemma Euler.current_sum (h : Euler a A) (hp : p.Prime) (hs : 3/8 < s.re) :
    Summable fun j => current a p j s :=
  (summable_geometric_of_lt_one (limit_nn h.pos.le p) (limit_lt A p)).of_norm_bounded
    (h.bound hp hs)
lemma Euler.rest (h : Euler a A) (hp : p.Prime) (hs : 3/8 < s.re) (u : ℕ) :
    ‖∑' j, current a p (j+u) s‖ ≤ 2*limit A p^u := by
  have ht := (summable_geometric_of_lt_one (limit_nn h.pos.le p)
    (limit_lt A p)).mul_right (limit A p^u)
  have hh (j : ℕ) : ‖current a p (j+u) s‖ ≤ limit A p^j * limit A p^u :=
    (h.bound hp hs _).trans_eq (pow_add _ _ _)
  have hn := ht.of_nonneg_of_le (fun _ => norm_nonneg _) hh
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hh ht).trans ?_)
  rw [tsum_mul_right,tsum_geometric_of_lt_one (limit_nn h.pos.le p) (limit_lt A p)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (limit_nn h.pos.le p) u)
  rw [inv_le_iff_one_le_mul₀ (by linarith [limit_lt A p])]
  linarith [limit_le A p]
lemma Euler.excess_le (h : Euler a A) (hp : p.Prime) (hs : 3/8 < s.re) :
    ‖excess a p s‖ ≤ 2*limit A p := by simpa only [excess,pow_one] using h.rest hp hs 1
lemma Euler.half (h : Euler a A) (hp : p.Prime) (hs : 3/8 < s.re) :
    ‖excess a p s‖ ≤ 1/2 := (h.excess_le hp hs).trans (by linarith [limit_le A p])
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.Taylor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
open Complex
lemma log_quad (hz : ‖z‖ ≤ 1/2) : ‖Complex.log (1+z) - (z-z^2/2)‖ ≤ ‖z‖^3 := by
  have he : Complex.logTaylor (2+1) z = z-z^2/2 := by
    norm_num [Complex.logTaylor,Finset.sum_range_succ]
    ring
  rw [← he]
  apply (Complex.norm_log_sub_logTaylor_le 2 (by linarith : ‖z‖ < 1)).trans
  rw [← div_eq_mul_inv,div_le_iff₀ (by norm_num : (0:ℝ) < ((2:ℕ):ℝ)+1),
    div_le_iff₀ (by linarith : 0 < 1-‖z‖),mul_assoc]
  exact le_mul_of_one_le_right (by positivity) (by push_cast;linarith)
lemma log_price {u v : ℂ} (hx : 0 ≤ A) (hz : ‖z‖ ≤ 1/2) (hb : ‖z‖ ≤ 2*A)
    (hu : ‖u‖ ≤ A) (h₁ : ‖z-u‖ ≤ 2*A^2) (h₂ : ‖z-u-v‖ ≤ 2*A^3) :
    ‖Complex.log (1+z) - (u+(v-u^2/2))‖ ≤ 13*A^3 := by
  have hv : ‖(z^2-u^2)/2‖ ≤ 3*A^3 := by
    rw [sq_sub_sq,norm_div,norm_mul,Complex.norm_ofNat,div_le_iff₀ (by norm_num)]
    have hp : ‖z+u‖ ≤ 3*A := (norm_add_le z u).trans (by linarith)
    have hh := mul_le_mul hp h₁ (norm_nonneg _) (by positivity : 0 ≤ 3*A)
    nlinarith only [hh,mul_le_mul h₁ hp (norm_nonneg _) (by positivity : 0 ≤ 2*A^2)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (z-z^2/2) _).trans ?_
  have he : z-z^2/2-(u+(v-u^2/2)) = z-u-v-(z^2-u^2)/2 := by ring
  rw [he]
  exact (add_le_add ((log_quad hz).trans (pow_le_pow_left₀ (norm_nonneg _) hb 3))
    ((norm_sub_le _ _).trans (add_le_add h₂ hv))).trans_eq (by ring)
def second (a : ℕ → ℂ) (p : ℕ) := a (p^2) - a p ^ 2 / 2
lemma second_term (hp : p.Prime) (a : ℕ → ℂ) (s : ℂ) :
    LSeries.term (second a) (2*s) p = current a p 2 s - (LSeries.term a s p)^2 / 2 := by
  rw [current,LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero),
    LSeries.term_of_ne_zero hp.ne_zero,LSeries.term_of_ne_zero hp.ne_zero,second,Nat.cast_pow,
    show (p:ℂ)^(2*s) = ((p:ℂ)^s)^2 by
      rw [two_mul,cpow_add _ _ (Nat.cast_ne_zero.mpr hp.ne_zero),sq],← ofReal_natCast,
    show ((p:ℝ):ℂ)^2 = (p:ℝ)*(↑(p:ℝ):ℂ) by ring,
    mul_cpow_ofReal_nonneg (by positivity) (by positivity),← sq,div_pow]
  ring
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.Residual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
def difference (a : ℕ → ℂ) (p : ℕ) (s : ℂ) :=
  Complex.log (1+excess a p s) - (LSeries.term a s p + LSeries.term (second a) (2*s) p)
def remainder (a : ℕ → ℂ) (s : ℂ) := ∑' p : Nat.Primes, difference a p s
lemma Euler.difference_bound (h : Euler a A) (hp : p.Prime) (hs : 3/8 < s.re) :
    ‖difference a p s‖ ≤ (13*A^3)*(p:ℝ)^(-(9/8:ℝ)) := by
  have hu : ‖LSeries.term a s p‖ ≤ limit A p := by
    simpa [current] using h.bound hp hs 1
  have he : excess a p s - LSeries.term a s p = ∑' j, current a p (j+2) s := by
    have ht := (summable_nat_add_iff 1).mpr (h.current_sum hp hs)
    rw [excess,Summable.tsum_eq_zero_add ht]
    simp only [current,zero_add,pow_one,add_sub_cancel_left]
  have he' : excess a p s - LSeries.term a s p - current a p 2 s =
      ∑' j, current a p (j+3) s := by
    have ht := (summable_nat_add_iff 2).mpr (h.current_sum hp hs)
    rw [he,Summable.tsum_eq_zero_add ht,zero_add,add_sub_cancel_left]
  have hn := limit_nn h.pos.le p
  rw [difference,second_term hp]
  apply (log_price hn (h.half hp hs) (h.excess_le hp hs) hu
    (by rw [he];exact h.rest hp hs 2) (by rw [he'];exact h.rest hp hs 3)).trans
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn (min_le_right (1/4:ℝ) (A*(p:ℝ)^(-(3/8:ℝ)))) 3)
    (by norm_num : (0:ℝ) ≤ 13))
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show -(3/8:ℝ)*((3:ℕ):ℝ) = -(9/8:ℝ) by norm_num,mul_assoc]
lemma Euler.positive (h : Euler a A) (hp : p.Prime) (hs : 3/8 < s.re) :
    0 < (1+excess a p s).re := by
  rw [Complex.add_re,Complex.one_re]
  have ht := (Complex.abs_re_le_norm _).trans (h.half hp hs)
  linarith [(abs_le.mp ht).1]
lemma Euler.excess_analytic (h : Euler a A) (hp : p.Prime) (hs : 3/8 < s.re) :
    AnalyticAt ℂ (excess a p) s := by
  have hu := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
    (limit_nn h.pos.le p) (limit_lt A p))
  have ho : IsOpen {w : ℂ | 3/8 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun j => current a p (j+1)) hu
    (fun _ _ _ => (current_deriv _ _ _ _).differentiableWithinAt) ho
    (fun j _ hz => h.bound hp hz (j+1))).analyticAt (ho.mem_nhds hs)
lemma Euler.difference_analytic (h : Euler a A) (hp : p.Prime) (hs : 3/8 < s.re) :
    AnalyticAt ℂ (difference a p) s := by
  have hx : AnalyticAt ℂ (fun s => LSeries.term a s p) s :=
    (show Differentiable ℂ (fun s => LSeries.term a s p) from
      fun s => (LSeries.hasDerivAt_term a p s).differentiableAt).analyticAt s
  have ht : Differentiable ℂ (fun z : ℂ => LSeries.term (second a) z p) :=
    fun z => (LSeries.hasDerivAt_term _ _ z).differentiableAt
  have hy : AnalyticAt ℂ (fun z : ℂ => LSeries.term (second a) (2*z) p) s :=
    (ht.comp (show Differentiable ℂ (fun z : ℂ => 2*z) by fun_prop)).analyticAt s
  exact ((analyticAt_const.add (h.excess_analytic hp hs)).clog (Or.inl
    (h.positive hp hs))).sub (hx.add hy)
lemma sum_primes : Summable fun p : Nat.Primes => (p:ℝ)^(-(9/8:ℝ)) :=
  Nat.Primes.summable_rpow.mpr (by norm_num)
lemma Euler.rem_analytic (h : Euler a A) (hs : 3/8 < s.re) :
    AnalyticAt ℂ (remainder a) s := by
  have ho : IsOpen {w : ℂ | 3/8 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun p : Nat.Primes => difference a p) (sum_primes.mul_left (13*A^3))
    (fun p _ hz => (h.difference_analytic p.property hz).differentiableAt.differentiableWithinAt)
    ho (fun p _ hz => h.difference_bound p.property hz)).analyticAt (ho.mem_nhds hs)
lemma Euler.rem_sum (h : Euler a A) (hs : 3/8 < s.re) :
    HasSum (fun p : Nat.Primes => difference a p s) (remainder a s) :=
  ((sum_primes.mul_left (13*A^3)).of_norm_bounded (fun p => h.difference_bound p.property hs)).hasSum
end GLPrime.Eisen.Higher.SecondLog
end
end

-- SecondLog.Expansion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.SecondLog
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
variable {A C : ℝ} {a b : ℕ → ℂ}
open GLPrime.Line.Series (current current_deriv excess selected selected_sum selected_bound bounded_sum bounded_abs)
lemma Euler.product (h : Euler a A) (hs : 2 < s.re) :
    HasProd (fun p : Nat.Primes => 1+excess a p s) (LSeries a s) := by
  have h₁ : LSeries.term a s 1 = 1 := by simp [h.one]
  have hm {m n : ℕ} (hc : m.Coprime n) :
      LSeries.term a s (m*n) = LSeries.term a s m * LSeries.term a s n := by
    simp only [LSeries.term_def₀ h.zero,h.mult _ _ hc,Nat.cast_mul,
      ← Complex.ofReal_natCast,Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have he := EulerProduct.eulerProduct_hasProd h₁ hm (h.converges s hs).norm
    (LSeries.term_zero _ _)
  refine he.congr_fun (fun p => ?_)
  have ht := h.current_sum p.property (by linarith : 3/8 < s.re)
  simpa only [excess,current,pow_zero,h₁] using ht.tsum_eq_zero_add.symm
lemma Euler.second_bound (h : Euler a A) (hp : p.Prime) :
    ‖second a p‖ ≤ 2*A^2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,norm_pow,Complex.norm_ofNat]
  linarith only [h.powers _ hp 2,pow_le_pow_left₀ (norm_nonneg _) (h.prime hp) 2,sq_nonneg A]
lemma Euler.expansion (h : Euler a A) (hs : 2 < s.re) :
    LSeries a s = Complex.exp (remainder a s +
      (LSeries (selected a) s + LSeries (selected (second a)) (2*s))) := by
  have ht : 3/8 < s.re := by linarith
  have ha := (h.rem_sum ht).add
    ((selected_sum h.pos.le (fun _ hp => h.prime hp) (s:=s) (by linarith)).add
      (selected_sum (by positivity : 0 ≤ 2*A^2) (fun _ hp => h.second_bound hp)
        (s:=2*s) (by simp;linarith)))
  refine (h.product hs).unique (ha.cexp.congr_fun (fun p => ?_))
  rw [Function.comp_apply,difference,sub_add_cancel,Complex.exp_log]
  intro he
  have hh := h.positive p.property ht
  rw [he,Complex.zero_re] at hh
  exact lt_irrefl _ hh
end GLPrime.Eisen.Higher.SecondLog
end
end

-- Trace.Beam
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
abbrev Weight := ℝ → ℂ
def block (d : ℕ) (a : ℕ → ℂ) (W : Weight) (x : ℝ) :=
  ∑' n : ℕ, Weyl.coeff d n * a n * W (x - Real.log n)
def entry (K : ℕ) (W : Weight) (x : ℝ) (r : ℕ) :=
  let d := r.gcd K
  let q := K/d
  block d (fun n => phase q n (rep q (r/d))) W (x-Real.log (d^2:ℕ))
def rhs (K : ℕ) (Y : Bool → Weight) (x : ℝ) (r : ℕ) :=
  data.ξ (-1) * fourier K (parity K (entry K (Y false) x) (entry K (Y true) x)) r
def Matches (W : Weight) (Y : Bool → Weight) :=
  ∀ (K : ℕ) [NeZero K], base^2 ∣ K → ∀ {r : ℕ}, r < K → ∀ x : ℝ,
    entry K W x r = rhs K Y (shift K x) r
def beam (F : ℂ → ℂ) (t x : ℝ) := kernel F x t
theorem block_eq (d : ℕ) (a : ℕ → ℂ) (F : ℂ → ℂ) (x t : ℝ) :
    block d a (beam F t) (x-Real.log (d^2:ℕ)) =
      ∑' n, row d F x t n * a n := by
  refine tsum_congr fun n => ?_
  rw [row,sample,Weyl.coeff,beam];ring
def dualBeam (t : ℝ) (p : Bool) := beam (mult p) (-t)
theorem entry_eq (hd : 0 < d) (hK : K = d*q) (ha : Nat.Coprime a q)
    (W : Weight) (x : ℝ) : entry K W x (d*a) =
      block d (fun n => phase q n (rep q a)) W (x-Real.log (d^2:ℕ)) := by
  simp only [entry,hK,Nat.gcd_mul_left,show a.gcd q=1 from ha,mul_one,
    Nat.mul_div_cancel_left _ hd]
theorem entry_beam {F : ℂ → ℂ} (hF : Strip F) (hr : r < K) (x t : ℝ) :
    entry K (beam F t) x r = cleanTest F K x t r := by
  have hk : 0 < K := (Nat.zero_le r).trans_lt hr
  have hg := Nat.gcd_pos_of_pos_right r hk
  have hd := Nat.gcd_dvd_right r K
  have hu : r/r.gcd K ∈ units (K/r.gcd K) :=
    mem_units.mpr ⟨(Nat.div_lt_div_right hg.ne' hd).mpr hr,Nat.coprime_div_gcd_div_gcd hg⟩
  rw [entry]
  rw [block_eq,(row_sum hF hg (Nat.mul_div_cancel' hd).symm hu x t).tsum_eq,
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
theorem beam_match (t : ℝ) : Matches (beam (fun _ => 1) t) (dualBeam t) := by
  intro K _ hk r hr x
  rw [entry_beam one_strip hr,Voronoi.form hk hr,rhs]
  unfold Voronoi.fourier
  apply congrArg (data.ξ (-1) * ·)
  apply congrArg ((rad K)⁻¹ * ·)
  refine sum_congr rfl fun a ha => congrArg (phase K r a * ·) ?_
  have hu := mem_range.mp ha
  unfold parity dualBeam
  rw [entry_beam (mult_strip _) hu,entry_beam (mult_strip _) (opposite_lt hu),
    entry_beam (mult_strip _) hu,entry_beam (mult_strip _) (opposite_lt hu)]
  rfl
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Family
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
def cost (d : ℕ) (a : ℕ → ℂ) (x : ℝ) (n : ℕ) :=
  ‖Weyl.coeff d n * a n‖ * Real.exp (x-Real.log n)
theorem cost_sum {M : ℝ} (hm : 0 ≤ M) {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ M) (d : ℕ) (x : ℝ) :
    Summable (cost d a x) := by
  obtain ⟨B,h⟩ := Weyl.controlled (show (0:ℝ) < 1/16 by norm_num)
  have hb : 0 ≤ B := zero_le_one.trans h.1
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun n => ?_) (Weyl.basic_sum.mul_left (B^5*M*Real.exp (3*(1/16)*Real.log d + x)))
  rw [cost,norm_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul (h.coeff_bound d n) (ha n)
    (norm_nonneg _) (by positivity)) (Real.exp_pos _).le).trans
  rw [mul_right_comm _ _ M,mul_assoc (B^5*M),← Real.exp_add,Weyl.basic,Weyl.fade,
    mul_assoc (B^5*M),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
  linarith [Real.log_natCast_nonneg n]
structure Family (F : ℝ → Weight) : Prop where
  bound : ∃ g : ℝ → ℝ, Integrable g ∧ ∀ t x, ‖F t x‖ ≤ g t * Real.exp x
  meas : ∀ x, Measurable (fun t => F t x)
def total (F : ℝ → Weight) : Weight := fun x => ∫ t, F t x
variable {F : ℝ → Weight}
theorem Family.block_ok (h : Family F) {M : ℝ} (hm : 0 ≤ M)
    {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ M) (d : ℕ) (x : ℝ) :
    Integrable (fun t => block d a (F t) x) ∧
    block d a (total F) x = ∫ t, block d a (F t) x := by
  obtain ⟨g,hg,hb⟩ := h.bound
  let f (n : ℕ) (t : ℝ) := Weyl.coeff d n * a n * F t (x - Real.log n)
  have hu : Spectral.Bound f g (cost d a x) := by
    refine ⟨hg,cost_sum hm ha d x,fun n => measurable_const.mul (h.meas _),?_⟩
    intro n t
    unfold f
    rw [norm_mul,cost,mul_left_comm (g t)]
    exact mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _)
  refine ⟨hu.int_sum,?_⟩
  refine Eq.trans ?_ hu.swap
  unfold block total
  refine tsum_congr fun n => ?_
  unfold f
  rw [integral_const_mul]
theorem Family.entry_ok (h : Family F) (hr : r < K) (x : ℝ) :
    Integrable (fun t => entry K (F t) x r) ∧
    entry K (total F) x r = ∫ t, entry K (F t) x r := by
  have hk : 0 < K := (Nat.zero_le r).trans_lt hr
  have hg := Nat.gcd_pos_of_pos_right r hk
  have hd := Nat.gcd_dvd_right r K
  have : NeZero (K/r.gcd K) := ⟨(Nat.div_pos (Nat.le_of_dvd hk hd) hg).ne'⟩
  exact h.block_ok zero_le_one (fun n => (Weyl.unit_phase (q:=K/r.gcd K) n _).le) (r.gcd K)
    (x-Real.log (r.gcd K ^2:ℕ))
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Lift
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
variable {W : Weight} {Y : Bool → Weight}
lemma integrate_parity {A B C D : ℝ → ℂ}
    (ha : Integrable A) (hb : Integrable B) (hc : Integrable C) (hd : Integrable D) :
    Integrable (fun t => (A t + B t)/2 - I*(C t - D t)/2) ∧
    (∫ t, (A t + B t)/2 - I*(C t - D t)/2) =
      ((∫ t, A t)+(∫ t, B t))/2 - I*((∫ t, C t)-(∫ t, D t))/2 := by
  have h1 : Integrable (fun t => (A t + B t)/2) := (ha.add hb).div_const _
  have h2 : Integrable (fun t => I*(C t - D t)/2) := ((hc.sub hd).const_mul _).div_const _
  refine ⟨h1.sub h2,?_⟩
  rw [integral_sub h1 h2,integral_div,integral_div,integral_const_mul,
    integral_add ha hb,integral_sub hc hd]
lemma integrate_finite (F : Bool → ℝ → ℕ → ℂ) (G : Bool → ℕ → ℂ)
    (h : ∀ p i, i < K → Integrable (fun t => F p t i) ∧ G p i = ∫ t, F p t i) (r : ℕ) :
    (∫ t, Voronoi.fourier K (parity K (F false t) (F true t)) r) =
      Voronoi.fourier K (parity K (G false) (G true)) r := by
  have hu {i} (hi : i < K) := integrate_parity
    (h false i hi).1 (h false _ (opposite_lt hi)).1 (h true i hi).1 (h true _ (opposite_lt hi)).1
  have he : ∀ i ∈ range K, Integrable (fun t => phase K r i *
      parity K (F false t) (F true t) i) :=
    fun i hi => (hu (mem_range.mp hi)).1.const_mul _
  unfold Voronoi.fourier
  rw [integral_const_mul,integral_finsetSum _ he]
  apply congrArg ((rad K)⁻¹ * ·)
  refine sum_congr rfl fun i hi => ?_
  have hv := mem_range.mp hi
  rw [integral_const_mul]
  apply congrArg (phase K r i * ·)
  unfold parity
  rw [(hu hv).2,(h false _ hv).2,(h false _ (opposite_lt hv)).2,
    (h true _ hv).2,(h true _ (opposite_lt hv)).2]
theorem Matches.integrate {F : ℝ → Weight} {H : Bool → ℝ → Weight}
    (h : ∀ t, Matches (F t) (fun p => H p t))
    (hf : Family F) (hh : ∀ p, Family (H p)) :
    Matches (total F) (fun p => total (H p)) := by
  intro K _ hK r hr x
  rw [(hf.entry_ok hr x).2]
  simp_rw [h _ K hK hr x]
  unfold rhs
  rw [integral_const_mul]
  exact congrArg (data.ξ (-1) * ·) (integrate_finite
    (fun p t => entry K (H p t) (shift K x))
    (fun p => entry K (total (H p)) (shift K x))
    (fun p _ hi => (hh p).entry_ok hi _) r)
def move (c : ℂ) (r : ℝ) (F : Weight) : Weight := fun x => c * F (x+r)
theorem move_block (c : ℂ) (r : ℝ) (d : ℕ) (a : ℕ → ℂ) (F : Weight) (x : ℝ) :
    block d a (move c r F) x = c * block d a F (x+r) := by
  rw [block,block,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [move,show x-Real.log n+r=x+r-Real.log n by ring,mul_left_comm]
theorem move_entry (c : ℂ) (r : ℝ) (K : ℕ) (F : Weight) (x : ℝ) (i : ℕ) :
    entry K (move c r F) x i = c * entry K F (x+r) i := by
  simp only [entry,move_block,sub_add_eq_add_sub]
theorem move_rhs (c : ℂ) (r : ℝ) (K : ℕ) (G : Bool → Weight) (x : ℝ) (i : ℕ) :
    rhs K (fun p => move c r (G p)) x i = c * rhs K G (x+r) i := by
  simp only [rhs,Voronoi.fourier,parity,move_entry]
  rw [mul_left_comm c, mul_left_comm c, mul_sum _ _ c]
  apply congrArg (data.ξ (-1) * ·)
  apply congrArg ((rad K)⁻¹ * ·)
  exact sum_congr rfl fun _ _ => by ring
theorem Matches.translate (h : Matches W Y) (c : ℂ) (r : ℝ) :
    Matches (move c r W) (fun p => move c (-r) (Y p)) := by
  intro K _ hk i hi x
  rw [move_entry,move_rhs,h K hk hi,shift,shift,show 3*Real.log K-(x+r) =
    3*Real.log K-x + -r by ring]
theorem Matches.cancel {c : ℂ} (hc : c ≠ 0)
    (h : Matches (move c 0 W) (fun p => move c 0 (Y p))) :
    Matches W Y := by
  intro K _ hk i hi x
  have hh := h K hk hi x
  rw [move_entry,move_rhs,add_zero,add_zero] at hh
  exact mul_left_cancel₀ hc hh
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Read
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm lifted_add param_meas gaussian gaussian_cont gaussian_int gaussian_mass gaussian_bounded mult mult_strip)
def synth (F : Weight) : Weight := fun x => ∫ p, F p * liftWave p x
def read (k : Weight) : Weight := fun p => ∫ x, k x * liftWave p x
def flip (k : Weight) : Weight := fun x => k (-x)
structure Load (k : Weight) : Prop where
  meas : Measurable k
  int : Integrable (fun x => ‖k x‖ * Real.exp x)
theorem lift_meas {α : Type} [MeasurableSpace α] {p z : α → ℝ}
    (hp : Measurable p) (hz : Measurable z) : Measurable (fun i => liftWave (p i) (z i)) := by
  unfold liftWave Weyl.E wave
  fun_prop
theorem read_meas {k : Weight} (h : Measurable k) : Measurable (read k) := by
  apply param_meas
  exact (h.comp measurable_snd).mul (lift_meas measurable_fst measurable_snd)
theorem synth_meas {F : Weight} (h : Measurable F) : Measurable (synth F) := by
  apply param_meas
  exact (h.comp measurable_snd).mul (lift_meas measurable_snd measurable_fst)
theorem synth_bound {F : Weight} (h : Integrable F) (x : ℝ) :
    ‖synth F x‖ ≤ (∫ p, ‖F p‖) * Real.exp x := by
  rw [synth,← integral_mul_const]
  apply norm_integral_le_of_norm_le (h.norm.mul_const _)
  exact .of_forall fun p => by rw [norm_mul,lifted_norm]
theorem neg_family {F : ℝ → Weight} (h : Family F) : Family (fun w : ℝ => F (-w)) := by
  obtain ⟨g,hg,hb⟩ := h.bound
  exact ⟨⟨fun w => g (-w),hg.comp_neg,fun w => hb (-w)⟩,fun x => (h.meas x).comp measurable_neg⟩
theorem neg_total (F : ℝ → Weight) : total (fun t : ℝ => F (-t)) = total F := by
  funext x
  exact integral_neg_eq_self (fun t => F t x) _
def orbit (F k : Weight) (w : ℝ) := move (k w) w (synth F)
variable {F k : Weight}
theorem orbit_family (hf : Measurable F) (hi : Integrable F) (hk : Load k) :
    Family (orbit F k) := by
  refine ⟨⟨fun w => (∫ p, ‖F p‖) * (‖k w‖ * Real.exp w),hk.int.const_mul _,?_⟩,?_⟩
  · intro w x
    rw [orbit,move,norm_mul]
    apply (mul_le_mul_of_nonneg_left (synth_bound hi _) (norm_nonneg _)).trans_eq
    rw [Real.exp_add];ring
  exact fun x => hk.meas.mul ((synth_meas hf).comp (measurable_const.add measurable_id))
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm lifted_add param_meas gaussian gaussian_cont gaussian_int gaussian_mass gaussian_bounded mult mult_strip)
variable {F k : Weight}
theorem orbit_int (hf : Measurable F) (hi : Integrable F) (hk : Load k) (z : ℝ) :
    Integrable (Function.uncurry (fun w p => k w * (F p * liftWave p (z+w))))
      (volume.prod volume) := by
  have hm : Measurable (fun a : ℝ × ℝ =>
      k a.1 * (F a.2 * liftWave a.2 (z+a.1))) :=
    (hk.meas.comp measurable_fst).mul ((hf.comp measurable_snd).mul
      (lift_meas measurable_snd (by fun_prop)))
  refine ((hk.int.mul_prod hi.norm).mul_const (Real.exp z)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with a
  simp only [Function.uncurry,norm_mul,lifted_norm,Real.exp_add]
  exact le_of_eq (by ring)
theorem orbit_value (hf : Measurable F) (hi : Integrable F) (hk : Load k) :
    total (orbit F k) = synth (fun p => F p * read k p) := by
  funext s
  simp only [total,orbit,move,synth,← integral_const_mul]
  rw [integral_integral_swap (orbit_int hf hi hk s)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [GLPrime.Eisen.Higher.Trace.read,← integral_const_mul,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [lifted_add]
  ring
def symbol (F : ℂ → ℂ) (p : ℝ) := F (line 1 p)
def cut (ψ : Weight) (v p : ℝ) := gaussian (p-v) * ψ p
def spectrum (k : Weight) (p : Bool) : Weight := fun t => symbol (mult p) t * read k t
theorem integrated_cut {G : ℂ → ℂ} (h : Strip G) (hk : Load k) (v : ℝ) :
    total (orbit (Spectral.ray G v) k) =
      synth (cut (fun p => symbol G p * read k p) v) := by
  rw [orbit_value (Spectral.ray_cont h v).measurable (Spectral.ray_int h v) hk]
  congr 1
  funext p
  rw [cut,Spectral.ray,symbol,mul_assoc]
theorem ray_beam {G : ℂ → ℂ} (h : Strip G) (v : ℝ) :
    beam G v = synth (Spectral.ray G v) := funext fun x => Spectral.right_edge h x v
theorem orbit_match (g : Weight) (v w : ℝ) :
    Matches (orbit (Spectral.ray (fun _ => 1) v) (flip g) w)
      (fun p => orbit (Spectral.ray (mult p) (-v)) g (-w)) := by
  have h := (beam_match v).translate (g (-w)) w
  unfold dualBeam at h
  simp only [ray_beam one_strip,ray_beam (mult_strip _)] at h
  exact h
theorem first (hk : Load k) (hn : Load (flip k)) (v : ℝ) :
    Matches (synth (cut (read (flip k)) v))
      (fun p => synth (cut (spectrum k p) (-v))) := by
  have hf := orbit_family (Spectral.ray_cont one_strip v).measurable
    (Spectral.ray_int one_strip v) hn
  have hh (p : Bool) := orbit_family (Spectral.ray_cont (mult_strip p) (-v)).measurable
    (Spectral.ray_int (mult_strip p) (-v)) hk
  have he := Matches.integrate (H:=fun p w => orbit (Spectral.ray (mult p) (-v)) k (-w))
    (orbit_match k v) hf (fun p => neg_family (hh p))
  simp only [neg_total,integrated_cut one_strip hn,integrated_cut (mult_strip _) hk] at he
  unfold spectrum
  simpa only [show symbol (fun _ => 1) = fun _ => 1 from rfl,one_mul] using he
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Modulate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm lifted_add param_meas gaussian gaussian_cont gaussian_int gaussian_mass gaussian_bounded mult mult_strip)
variable {ψ : Weight}
theorem cut_meas (h : Measurable ψ) : Measurable (Function.uncurry (cut ψ)) := by
  unfold Function.uncurry cut
  exact (gaussian_cont.measurable.comp (measurable_snd.sub measurable_fst)).mul
    (h.comp measurable_snd)
theorem single_cut (h : Measurable ψ) (hi : Integrable ψ) (v : ℝ) :
    Integrable (cut ψ v) := by
  have hm : Measurable (cut ψ v) :=
    (gaussian_cont.measurable.comp (measurable_id.sub (measurable_const (a:=v)))).mul h
  refine (hi.norm.const_mul (Real.exp (1/2))).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  rw [cut,norm_mul]
  exact mul_le_mul_of_nonneg_right (gaussian_bounded _) (norm_nonneg _)
theorem joint_cut (h : Measurable ψ) (hi : Integrable ψ) :
    Integrable (Function.uncurry (cut ψ)) (volume.prod volume) := by
  rw [integrable_prod_iff' (cut_meas h).aestronglyMeasurable]
  constructor
  · exact .of_forall fun p => (gaussian_int.comp_sub_left p).mul_const (ψ p)
  have he (p : ℝ) :
      (∫ v, ‖Function.uncurry (cut ψ) (v,p)‖) =
        (∫ z, ‖gaussian z‖) * ‖ψ p‖ := by
    simp only [Function.uncurry,cut,norm_mul,integral_mul_const]
    rw [integral_sub_left_eq_self (fun z => ‖gaussian z‖)]
  simpa only [he] using hi.norm.const_mul (∫ z, ‖gaussian z‖)
def family (ψ : Weight) (v : ℝ) := synth (cut ψ v)
theorem joint_lift (h : Measurable ψ) (hi : Integrable ψ) (z : ℝ) :
    Integrable (Function.uncurry (fun v p => cut ψ v p * liftWave p z))
      (volume.prod volume) := by
  have hm := (cut_meas h).mul (lift_meas measurable_snd (measurable_const (a:=z)))
  refine ((joint_cut h hi).norm.mul_const (Real.exp z)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with a
  simp only [Function.uncurry,norm_mul,lifted_norm,le_refl]
theorem family_bound (h : Measurable ψ) (hi : Integrable ψ) :
    Family (family ψ) := by
  refine ⟨⟨fun v => ∫ p, ‖cut ψ v p‖, (joint_cut h hi).norm.integral_prod_left,fun v s => synth_bound (single_cut h hi v) s⟩,?_⟩
  · intro s
    apply param_meas
    exact (cut_meas h).mul (lift_meas measurable_snd (measurable_const (a:=s)))
theorem family_integral (h : Measurable ψ) (hi : Integrable ψ) :
    total (family ψ) = move (mass:ℂ) 0 (synth ψ) := by
  funext s
  simp only [total,family,move,add_zero,synth]
  rw [integral_integral_swap (joint_lift h hi s),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [cut,integral_mul_const]
  rw [integral_sub_left_eq_self gaussian,gaussian_mass,mul_assoc]
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Modes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm lifted_add param_meas gaussian gaussian_cont gaussian_int gaussian_mass gaussian_bounded mult mult_strip)
theorem symbol_cont {F : ℂ → ℂ} (h : Strip F) : Continuous (symbol F) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  exact (h.diff _ (by simp [Set.mem_Icc])).continuousAt.comp (line_cont 1).continuousAt
theorem spectrum_meas {k : Weight} (h : Measurable k) (p : Bool) :
    Measurable (spectrum k p) :=
  (symbol_cont (mult_strip p)).measurable.mul (read_meas h)
structure Modes (k : Weight) : Prop where
  plus : Load k
  minus : Load (flip k)
  direct_int : Integrable (read (flip k))
  dual_int : ∀ p, Integrable (spectrum k p)
theorem Modes.second {k : Weight} (h : Modes k) :
    Matches (synth (read (flip k))) (fun p => synth (spectrum k p)) := by
  have hd := read_meas h.minus.meas
  have hm := spectrum_meas h.plus.meas
  have hh (p : Bool) := family_bound (hm p) (h.dual_int p)
  have he := Matches.integrate (H:=fun p v => family (spectrum k p) (-v))
    (F:=family (read (flip k))) (first h.plus h.minus) (family_bound hd h.direct_int)
    (fun p => neg_family (hh p))
  simp only [neg_total,family_integral hd h.direct_int,
    family_integral (hm _) (h.dual_int _)] at he
  exact Matches.cancel (ofReal_ne_zero.mpr mass_pos.ne') he
open Weyl (E E_norm)
def weighted (k : Weight) : Weight := fun x => k x * E (-x)
theorem weighted_cont {k : Weight} (h : Continuous k) : Continuous (weighted k) := by
  exact h.mul (by unfold E;fun_prop)
theorem weighted_int {k : Weight} (h : Continuous k) (hn : Load (flip k)) :
    Integrable (weighted k) := by
  refine hn.int.comp_neg.mono' (weighted_cont h).aestronglyMeasurable ?_
  filter_upwards with x
  simp [weighted,E_norm,flip]
theorem weighted_spec (k : Weight) (w : ℝ) :
    𝓕 (weighted k) w = read (flip k) (2*π*w) := by
  rw [Real.fourier_eq',GLPrime.Eisen.Higher.Trace.read,← integral_neg_eq_self
    (fun z => flip k z * liftWave (2*π*w) z)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [Real.inner_apply,smul_eq_mul,weighted,liftWave,wave,flip,neg_neg]
  push_cast
  ring_nf
end GLPrime.Eisen.Higher.Trace
end
end

-- Trace.Match
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Trace
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped FourierTransform
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Voronoi
open Spectral (mult mult_strip)
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K a : ℕ}
open Spectral (liftWave lifted_norm lifted_add param_meas gaussian gaussian_cont gaussian_int gaussian_mass gaussian_bounded mult mult_strip)
open Weyl (E E_add E_zero)
def tp : ℂ := 2*π
theorem tp_cast : tp = ↑(2*π:ℝ) := by simp [tp]
theorem synth_eq (k : Weight) (x : ℝ) :
    tp⁻¹ * synth (read (flip k)) x = E x * 𝓕⁻ (𝓕 (weighted k)) x := by
  have hh := Measure.integral_comp_mul_left (fun t => read (flip k) t * liftWave t x) (2*π)
  rw [abs_inv,abs_of_pos (by positivity : 0 < 2*π),real_smul,ofReal_inv] at hh
  rw [synth,tp_cast,← hh,Real.fourierInv_eq',← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [weighted_spec,Real.inner_apply,smul_eq_mul,liftWave,wave]
  push_cast
  ring_nf
def image (k : Weight) (p : Bool) := move tp⁻¹ 0 (synth (spectrum k p))
theorem Modes.matches {k : Weight} (h : Modes k) (hc : Continuous k) :
    Matches k (image k) := by
  have hs : Integrable (𝓕 (weighted k)) := by
    rw [funext (weighted_spec k)]
    exact (integrable_comp_mul_left_iff _ (show 2*π ≠ 0 by positivity)).mpr h.direct_int
  have hv := (weighted_cont hc).fourierInv_fourier_eq (weighted_int hc h.minus) hs
  have he : move tp⁻¹ 0 (synth (read (flip k))) = k := by
    funext x
    rw [move,add_zero,synth_eq,hv,weighted,mul_left_comm,← E_add,add_neg_cancel,E_zero,mul_one]
  have hh := h.second.translate tp⁻¹ 0
  rw [he,neg_zero] at hh
  exact hh
end GLPrime.Eisen.Higher.Trace
end
end

-- Barnes.PJGamma
section
namespace GLPrime.Eisen.Higher.Hankel
open Complex Finset Filter MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
open scoped Real FourierTransform
def right := {z : ℂ | 0 < z.re}
theorem right_open : IsOpen right := isOpen_lt continuous_const continuous_re
theorem right_pre : IsPreconnected right :=
  (convex_halfSpace_gt reCLM.isLinear 0).isPreconnected
theorem right_one : (1:ℂ) ∈ right := by simp [right]
def euler (a b : ℂ) (x : ℝ) := (x:ℂ)^(a-1) * cexp (-(b*x))
def decay (a b x : ℝ) := x^(a-1) * Real.exp (-(b*x))
theorem decay_int {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (decay a b) (Set.Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  unfold decay
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb]
  exact (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos ha)).ne'
theorem euler_norm (a b : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖euler a b x‖ = decay a.re b.re x := by
  rw [euler,norm_mul,norm_cpow_eq_rpow_re_of_pos hx,norm_exp]
  simp [decay]
theorem euler_meas (a b : ℂ) : Measurable (euler a b) := by
  unfold euler
  fun_prop
theorem euler_int {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (euler a b) (Set.Ioi 0) := by
  refine (decay_int ha hb).mono' (euler_meas a b).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (euler_norm _ _ hx).le
def laplace (a b : ℂ) := ∫ x in Set.Ioi (0:ℝ), euler a b x
theorem laplace_diff {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    DifferentiableAt ℂ (laplace a) b := by
  let U := {w : ℂ | b.re/2 < w.re}
  have hu : IsOpen U := isOpen_lt continuous_const continuous_re
  refine Arch.integral_holo (F:=euler a) hu (half_lt_self hb)
    (fun w => (euler_meas a w).aestronglyMeasurable) (.of_forall (fun x => ?_))
    (decay_int ha (half_pos hb)) ?_
  · exact (show Differentiable ℂ (fun w => euler a w x) by unfold euler;fun_prop).differentiableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  intro w hw
  rw [euler_norm _ _ hx,decay,decay]
  have hp := Set.mem_Ioi.mp hx
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (le_of_lt hw) hp.le))) (by positivity)
end
end GLPrime.Eisen.Higher.Hankel
end

end Ogp01AnglesTypicalProof
