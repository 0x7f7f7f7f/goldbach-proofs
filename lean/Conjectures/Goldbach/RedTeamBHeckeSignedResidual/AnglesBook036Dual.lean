import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook035Dual
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book036Dual, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Dual.Expansion
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {A B : ℕ} {neg p₀ : Bool}
open Adjoint (parity)
open Select (tag turn packet joint chord raised twist lift slot shift)
variable {M L Q P ω : ℝ} {p : Bool}
def guarded (χ : DirichletCharacter ℂ w) (e d i l j : ℕ) (p : Bool)
    (x t u : ℝ) (a : ℕ × ℕ) :=
  if odd χ = !p then parcel m₀ ψ χ e d i l j p x t u a else 0
lemma guarded_sum (χ : DirichletCharacter ℂ w) (e d i l j : ℕ) (p : Bool) (x t u : ℝ) :
    Summable (guarded m₀ ψ χ e d i l j p x t u) := by
  by_cases ht : odd χ = !p
  · exact (parcel_sum m₀ ψ χ e d i l j p x t u).congr (fun _ => (ite_eq_left ht).symm)
  simp only [show guarded m₀ ψ χ e d i l j p x t u = fun _ => 0 from
    funext fun a => ite_eq_right ht,summable_zero]
variable [NeZero b]
def batch (d r i l : ℕ) (j : ZMod b) (p : Bool) :=
  turn ψ p * Periodic.hat (ψ^3 : DirichletCharacter ℂ b) j * (fixed m₀ d r i l * ψ l)
lemma guards (χ : DirichletCharacter ℂ w) (e d r i l : ℕ) (j : ZMod b) (x t u : ℝ) :
    ∑ p : Bool, batch m₀ ψ d r i l j p *
      ∑' a, guarded m₀ ψ χ e d i l j.val p x t u a =
    batch m₀ ψ d r i l j (parity (Select.lift e χ)) *
      ∑' a, parcel m₀ ψ χ e d i l j.val (parity (Select.lift e χ)) x t u a := by
  rw [parity_odd,odd_lift,Fintype.sum_bool]
  cases h : odd χ <;> simp [guarded,h]
lemma joint_expand [NeZero (w*e)] (h : b^2 ∣ w*e) (χ : DirichletCharacter ℂ w)
    (d r : ℕ) (x t u : ℝ) :
    joint m₀ ψ (Select.lift e χ) d r x t u =
    ∑ i ∈ support d r, ∑ l ∈ support d r, ∑ j : ZMod b, ∑ p : Bool,
      batch m₀ ψ d r i l j p * ∑' a, guarded m₀ ψ χ e d i l j.val p x t u a := by
  rw [joint,packet_pair,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Select.multiplierG,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [guards,batch,mul_assoc,mul_assoc,← tsum_mul_left]
  simp_rw [pairLeg_eq m₀ ψ h,tsum_mul_left]
  ring
end GLPrime.Eisen.Quartic.Dual
end
end

-- Dual.Cell
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {A B : ℕ} {neg p₀ : Bool}
open Adjoint (parity)
open Select (tag turn packet joint chord raised twist lift slot shift)
variable {M L Q P ω : ℝ} {p : Bool}
def frame (d r e i l j : ℕ) (p neg : Bool) (M L ω t u : ℝ) : Frame :=
  ⟨m₀,index b d r e i l,color ψ d r e i l j neg,p,tag ψ p,neg,M,L,ω,t,u⟩
def weightAt (Q ω : ℝ) (c : ℕ) := amp ω (c/Q)
lemma index_valid (hb : 0 < b) (hd : 0 < d) (hr : 0 < r) (he : 0 < e)
    (hi : i ∈ support d r) (hl : l ∈ support d r) : (index b d r e i l).Valid :=
  ⟨hd,hr,Nat.mul_pos hb he,Nat.pos_of_mem_divisors hi,Nat.pos_of_mem_divisors hl⟩
lemma centered (d i b e v : ℕ) (x : ℝ) :
    center d i (b*e) v x = Select.center d (b*v*e) i x := by
  rw [center,Select.center,Adjoint.conductor,show v*(b*e) = b*v*e by ring]
lemma source_eq (hs : (index b d r e i l).Valid)
    (hv : 0 < v) (hq : 0 < Q) (hM : M = Q^3/Real.exp x)
    (j : ℕ) (p neg : Bool) (L ω t u : ℝ) :
    (frame m₀ ψ d r e i l j p neg M L ω t u).source ((index b d r e i l).pt Q v) =
      body m₀ ψ d (b*v*e) i l p x t u := by
  simp only [Frame.source,frame,dualTerm,focal_center hs hq hv hM,terms_eq,body,seq]
  simp only [index,centered]
lemma repeated (hb : 0 < b) : b^2 ∣ b*v*e ↔ b ∣ v*e := by
  rw [sq,mul_assoc,mul_dvd_mul_iff_left (Nat.ne_of_gt hb)]
lemma weight_eq (d r e i l v : ℕ) (Q ω : ℝ) :
    amp ω ((index b d r e i l).pt Q v) = weightAt Q ω (d*r*e*(b*v)) := by
  rw [Slot.pt,index,Slot.step,weightAt]
  simp only [Nat.cast_mul]
  ring_nf
lemma cell_zero (hb : 0 < b) (h : ¬ b^2 ∣ b*v*e) (d r i l j : ℕ) (p neg : Bool)
    (M L ω t u Q : ℝ) (a : ℕ × ℕ) :
    (frame m₀ ψ d r e i l j p neg M L ω t u).cell Q v a = 0 := by
  simp [Frame.cell,Frame.ink,frame,color,ink,mt (repeated hb).mpr h]
lemma cell_eq (hb : 0 < b) (hr : 0 < r) (he : 0 < e) (hv : 0 < v)
    (hs : (index b d r e i l).Valid) (h : b^2 ∣ b*v*e)
    (hq : 0 < Q) (hM : M = Q^3/Real.exp x) (j : ℕ) (p neg : Bool)
    (L ω t u : ℝ) (a : ℕ × ℕ) :
    (frame m₀ ψ d r e i l j p neg M L ω t u).cell Q v a =
    weightAt Q ω (d*r*e*(b*v)) / (b*v*e*r).totient *
      (allowed e (b*v) neg (l*a.1) (i*a.2*shift b (b*v*e) j) *
      (conj (ψ a.2) * body m₀ ψ d (b*v*e) i l p x t u a)) := by
  rw [Frame.cell,Frame.model]
  change (if active (index b d r e i l) neg v a then
    ink ψ e r i j neg (diff neg (l*a.1) (i*a.2)/v) a.2 v *
    (amp ω ((index b d r e i l).pt Q v) *
    (frame m₀ ψ d r e i l j p neg M L ω t u).source ((index b d r e i l).pt Q v) a)
    else 0) = _
  rw [source_eq m₀ ψ hs hv hq hM,weight_eq,allowed,compatible hb hv he h,ink,
    ratio_eq (Nat.mul_pos hb hv) he hr,active,index]
  simp only [(repeated hb).mp h,true_and]
  split_ifs <;> first | ring1 | tauto
end GLPrime.Eisen.Quartic.Dual
end
end

-- Dual.Gather
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {A B : ℕ} {neg p₀ : Bool}
open Adjoint (parity)
open Select (tag turn packet joint chord raised twist lift slot shift)
variable {M L Q P ω : ℝ} {p : Bool}
variable [NeZero b]
def paritySign (p neg : Bool) : ℂ := if neg then (sign (!p):ℂ) else 1
lemma parity_norm (p neg : Bool) : ‖paritySign p neg‖ = 1 := by
  cases p <;> cases neg <;> simp [paritySign,sign]
omit [NeZero b] in
lemma guarded_eq [NeZero w] (e d i l j : ℕ) (p : Bool) (x t u : ℝ) (a : ℕ × ℕ) :
    ∑ χ : DirichletCharacter ℂ w, guarded m₀ ψ χ e d i l j p x t u a =
    (allowed e w false (l*a.1) (i*a.2*shift b (w*e) j) +
    (sign (!p):ℂ) * allowed e w true (l*a.1) (i*a.2*shift b (w*e) j))/2 *
      (conj (ψ a.2) * body m₀ ψ d (w*e) i l p x t u a) := by
  rw [← parity_sum,sum_mul]
  simp only [guarded,parcel,ite_mul,zero_mul]
lemma gather_point [NeZero (b*v)] (hr : 0 < r) (he : 0 < e) (hv : 0 < v)
    (hs : (index b d r e i l).Valid) (h : b^2 ∣ b*v*e)
    (hq : 0 < Q) (hM : M = Q^3/Real.exp x) (j : ℕ) (p : Bool)
    (L ω t u : ℝ) (a : ℕ × ℕ) :
    weightAt Q ω (d*r*e*(b*v)) / (b*v*e*r).totient *
      ∑ χ : DirichletCharacter ℂ (b*v), guarded m₀ ψ χ e d i l j p x t u a =
    ∑ neg : Bool, paritySign p neg / 2 *
      (frame m₀ ψ d r e i l j p neg M L ω t u).cell Q v a := by
  rw [guarded_eq,Fintype.sum_bool]
  simp only [cell_eq m₀ ψ (NeZero.pos b) hr he hv hs h hq hM,paritySign,ite_true,
    Bool.false_eq_true,ite_false]
  ring
lemma gather [NeZero (b*v)] (hr : 0 < r) (he : 0 < e) (hv : 0 < v)
    (hs : (index b d r e i l).Valid) (h : b^2 ∣ b*v*e)
    (hq : 0 < Q) (hM : M = Q^3/Real.exp x) (j : ℕ) (p : Bool)
    (L ω t u : ℝ) :
    weightAt Q ω (d*r*e*(b*v)) / (b*v*e*r).totient *
      ∑ χ : DirichletCharacter ℂ (b*v), ∑' a, guarded m₀ ψ χ e d i l j p x t u a =
    ∑ neg : Bool, paritySign p neg / 2 *
      ∑' a, (frame m₀ ψ d r e i l j p neg M L ω t u).cell Q v a := by
  rw [← Summable.tsum_finsetSum (f := fun χ => guarded m₀ ψ χ e d i l j p x t u)
      (fun χ _ => guarded_sum m₀ ψ χ e d i l j p x t u),← tsum_mul_left]
  simp_rw [gather_point m₀ ψ hr he hv hs h hq hM j p L ω t u]
  rw [Summable.tsum_finsetSum (f := fun neg a => paritySign p neg / 2 *
      (frame m₀ ψ d r e i l j p neg M L ω t u).cell Q v a)
    (fun neg _ => (Frame.cell_sum _ Q v).mul_left _)]
  simp_rw [tsum_mul_left]
def layer (d r e i l : ℕ) (j : ZMod b) (p neg : Bool) :=
  if b.Coprime d ∧ b.Coprime r then
    ψ d * Select.mu e * batch m₀ ψ d r i l j p * (paritySign p neg / 2) else 0
lemma slot_point (hd : 0 < d) (hr : 0 < r) (he : 0 < e) (hv : 0 < v)
    (hq : 0 < Q) (hM : M = Q^3/Real.exp x) (L ω t u : ℝ) :
    weightAt Q ω (d*r*e*(b*v)) * Select.slot m₀ ψ d r e (b*v) x t u =
    ∑ i ∈ support d r, ∑ l ∈ support d r, ∑ j : ZMod b, ∑ p : Bool, ∑ neg : Bool,
      layer m₀ ψ d r e i l j p neg *
      ∑' a, (frame m₀ ψ d r e i l j.val p neg M L ω t u).cell Q v a := by
  have hb := NeZero.pos b
  by_cases hc : b.Coprime d ∧ b.Coprime r
  case neg =>
    simp only [Select.slot,layer,ite_eq_right hc,zero_mul,sum_const_zero,mul_eq_zero]
    exact Or.inr (ite_eq_right (fun h => hc ⟨h.1,h.2.1⟩))
  by_cases h : b^2 ∣ b*v*e
  case neg => simp [Select.slot,h,cell_zero m₀ ψ hb h]
  let _ : NeZero (b*v) := ⟨by positivity⟩
  let _ : NeZero (b*v*e) := ⟨by positivity⟩
  rw [Select.slot,ite_eq_left ⟨hc.1,hc.2,h,dvd_mul_right _ _⟩]
  simp_rw [joint_expand m₀ ψ h]
  rw [sum_comm]
  simp only [mul_div_assoc',mul_sum,sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_div,← mul_sum,← mul_sum,← mul_sum]
  simp only [layer,ite_eq_left hc,mul_assoc]
  rw [← mul_sum,← mul_sum,← mul_sum,← gather m₀ ψ hr he hv (index_valid hb hd hr he hi hl) h hq hM]
  ring
end GLPrime.Eisen.Quartic.Dual
end
end

-- Dual.Link
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {A B : ℕ} {neg p₀ : Bool}
open Adjoint (parity)
open Select (tag turn packet joint chord raised twist lift slot shift)
variable {M L Q P ω : ℝ} {p : Bool}
variable [NeZero b]
def vbox (b d r e : ℕ) (L Q : ℝ) := (index b d r e 1 1).box L Q
lemma column_box (hd : 0 < d) (hr : 0 < r) (he : 0 < e)
    (hL : 0 ≤ L) (hq : 0 < Q) (W : ℕ → ℂ) (x t u : ℝ) :
    Select.column m₀ ψ ⌊L*Q⌋₊ W d r e x t u =
      ∑ v ∈ vbox b d r e L Q, W (d*r*e*(b*v)) * Select.slot m₀ ψ d r e (b*v) x t u := by
  have hb := NeZero.pos b
  let s := Icc 1 (⌊L*Q⌋₊/(d*r*e))
  let f := fun w => W (d*r*e*w) * Select.slot m₀ ψ d r e w x t u
  have hs : (index b d r e 1 1).Valid := ⟨hd,hr,Nat.mul_pos hb he,Nat.zero_lt_one,Nat.zero_lt_one⟩
  have hbox (v : ℕ) : v ∈ vbox b d r e L Q ↔ b*v ∈ s := by
    have hpos : 0 < d*r*e := by positivity
    rw [vbox,hs.in_box hL hq,show b*v ∈ s ↔ _ from mem_Icc,
      Nat.le_div_iff_mul_le hpos,index]
    change 0 < v ∧ d*(v*(b*e)*r) ≤ _ ↔ 0 < b*v ∧ _
    rw [show d*(v*(b*e)*r) = b*v*(d*r*e) by ring,Nat.mul_pos_iff_of_pos_left hb]
  rw [Select.column_eq m₀ ψ _ _ hd hr he]
  change ∑ w ∈ s, f w = ∑ v ∈ vbox b d r e L Q, f (b*v)
  have hf : ∑ w ∈ s.filter (fun w => b ∣ w), f w = ∑ w ∈ s, f w := by
    apply sum_subset (filter_subset _ _)
    intro w hw hw'
    have hn : ¬ b ∣ w := fun hh => hw' (mem_filter.mpr ⟨hw,hh⟩)
    simp [f,Select.slot,hn]
  rw [← hf]
  symm
  refine sum_bij (fun v _ => b*v) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun v hv => mem_filter.mpr ⟨(hbox v).mp hv,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hb h
  intro w hw
  obtain ⟨hh,v,rfl⟩ := mem_filter.mp hw
  exact ⟨v,(hbox v).mpr hh,rfl⟩
lemma value_eq (f : Frame) (Q : ℝ) :
    f.value Q = ∑ v ∈ f.s.box f.L Q, ∑' a, f.cell Q v a :=
  Summable.tsum_finsetSum (f := fun v => f.cell Q v) (fun v _ => f.cell_sum Q v)
def run (d r e : ℕ) (M L ω t u Q : ℝ) :=
    ∑ i ∈ support d r, ∑ l ∈ support d r, ∑ j : ZMod b, ∑ p : Bool, ∑ neg : Bool,
      layer m₀ ψ d r e i l j p neg *
       (frame m₀ ψ d r e i l j.val p neg M L ω t u).value Q
lemma column_link (hd : 0 < d) (hr : 0 < r) (he : 0 < e)
    (hL : 0 ≤ L) (hq : 0 < Q) (hM : M = Q^3/Real.exp x) (ω t u : ℝ) :
    Select.column m₀ ψ ⌊L*Q⌋₊ (weightAt Q ω) d r e x t u =
    run m₀ ψ d r e M L ω t u Q := by
  rw [column_box m₀ ψ hd hr he hL hq]
  refine (sum_congr rfl (fun v hv => slot_point m₀ ψ hd hr he (mem_Icc.mp hv).1
    hq hM L ω t u)).trans ?_
  rw [run,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun neg _ => ?_
  rw [value_eq,← mul_sum]
  rfl
def total (H : ℕ) (M L ω t u Q : ℝ) :=
  ∑ d ∈ Icc 1 H, ∑ r ∈ Icc 1 H, ∑ e ∈ Icc 1 H, run m₀ ψ d r e M L ω t u Q
theorem link (hL : 0 ≤ L) (hq : 0 < Q) (hM : M = Q^3/Real.exp x) (H : ℕ) (ω t u : ℝ) :
    Select.surface m₀ ψ ⌊L*Q⌋₊ H (weightAt Q ω) x t u = total m₀ ψ H M L ω t u Q := by
  refine sum_congr rfl fun d hd => sum_congr rfl fun r hr => sum_congr rfl fun e he => ?_
  exact column_link m₀ ψ (mem_Icc.mp hd).1 (mem_Icc.mp hr).1 (mem_Icc.mp he).1 hL hq hM _ _ _
end GLPrime.Eisen.Quartic.Dual
end
end

-- Dual.Count
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {A B : ℕ} {neg p₀ : Bool}
open Adjoint (parity)
open Select (tag turn packet joint chord raised twist lift slot shift)
variable {M L Q P ω : ℝ} {p : Bool}
open Band
structure Budget (m₀ : Datum) (b : ℕ) (B L M t u ω : ℝ) (H : ℕ) : Prop where
  prices : Frame.Prices m₀ B
  width : 1 ≤ L
  base : (b:ℝ) ≤ B
  repeat_bound : (b:ℝ)*H ≤ B
  cap : L ≤ B
  length : 1 ≤ M
  level : (H:ℝ)^6 ≤ B
  left : 1+|t| ≤ B
  right : 1+|u| ≤ B
  freq : |ω| ≤ B
  center : momentCost 0 ≤ B
  slope : momentCost 1 ≤ B
structure SizedAt (m₀ : Datum) (b : ℕ) (B L M t u ω : ℝ) (H : ℕ) (Q x : ℝ) : Prop extends Budget m₀ b B L M t u ω H where
  q : 1 ≤ Q
  short : M ≤ B*Q
  scale : M = Q^3 / Real.exp x
  wide : H ≤ ⌊L*Q⌋₊
variable {m₀ : Datum} {H : ℕ} {B y : ℝ}
theorem Budget.large (h : Budget m₀ b B L M t u ω H) : 2 ≤ B :=
  le_trans (by norm_num) h.prices.tall
theorem Budget.one (h : Budget m₀ b B L M t u ω H) : 1 ≤ B := h.width.trans h.cap
theorem Budget.pos (h : Budget m₀ b B L M t u ω H) : 0 < B := zero_lt_one.trans_le h.one
theorem Budget.level_le (h : Budget m₀ b B L M t u ω H) : (H:ℝ) ≤ B := by
  rcases Nat.eq_zero_or_pos H with rfl|hh
  · simpa using h.pos.le
  exact (le_self_pow₀ (by exact_mod_cast hh : (1:ℝ) ≤ H) (by decide : 6 ≠ 0)).trans h.level
theorem Budget.small (h : Budget m₀ b B L M t u ω H) (hd : d ∈ Icc 1 H) : (d:ℝ) ≤ B :=
  (Nat.cast_le.mpr (mem_Icc.mp hd).2).trans h.level_le
theorem Budget.cube (h : Budget m₀ b B L M t u ω H) (hd : d ∈ Icc 1 H) (hr : r ∈ Icc 1 H) :
    (((d*r)^3:ℕ):ℝ) ≤ B := by
  apply le_trans _ h.level
  rw [Nat.cast_pow,Nat.cast_mul,show (H:ℝ)^6 = ((H:ℝ)*H)^3 by ring]
  gcongr
  · exact (mem_Icc.mp hd).2
  exact (mem_Icc.mp hr).2
theorem Budget.index (h : Budget m₀ b B L M t u ω H) (hd : d ∈ Icc 1 H) (hr : r ∈ Icc 1 H)
    (hi : i ∈ support d r) : (i:ℝ) ≤ B :=
  (Nat.cast_le.mpr (Nat.le_of_dvd (pow_pos (Nat.mul_pos (mem_Icc.mp hd).1
    (mem_Icc.mp hr).1) 3) (Nat.dvd_of_mem_divisors hi))).trans (h.cube hd hr)
theorem Budget.subpower (h : Budget m₀ b B L M t u ω H) {n : ℕ} (k : ℕ)
    (hn : (n:ℝ) ≤ B^k) : tauD n ≤ B^(k+1) := by
  apply (h.prices.divisor _).trans
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity) hn Frame.ε_pos.le).trans
    ((Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ h.one)
      (by norm_num [Frame.ε] : Frame.ε ≤ 1)).trans_eq (Real.rpow_one _))) h.pos.le
theorem Budget.count (h : Budget m₀ b B L M t u ω H) (hd : d ∈ Icc 1 H) (hr : r ∈ Icc 1 H) :
    ((support d r).card:ℝ) ≤ B^2 :=
  h.subpower (n:=(d*r)^3) 1 (by rw [pow_one]; exact h.cube hd hr)
theorem Budget.coeff (h : Budget m₀ b B L M t u ω H) (hd : d ∈ Icc 1 H) (hr : r ∈ Icc 1 H)
    (hi : i ∈ support d r) : ‖coeffAt m₀ d r i‖ ≤ B^15 := by
  have hp := Nat.mul_pos (mem_Icc.mp hd).1 (Nat.pos_of_mem_divisors hi)
  have he : (1:ℝ) ≤ (d*i:ℕ) := by exact_mod_cast hp
  have hm : ((d*i:ℕ):ℝ) ≤ B^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul (h.small hd) (h.index hd hr hi) (by positivity) h.pos.le
  rw [coeffAt,norm_mul,norm_raw hp]
  apply (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos he
    (by norm_num : -(1/2:ℝ) ≤ 0))).trans
  apply (remove_bound m₀ d r i).trans
  apply (pow_le_pow_left₀ (tauD_nn _) (h.subpower 2 hm) 5).trans_eq
  rw [← pow_mul]
variable [NeZero b]
theorem SizedAt.frame_bound (h : SizedAt m₀ b B L M t u ω H Q x)
    (hd : d ∈ Icc 1 H) (hr : r ∈ Icc 1 H) (he : e ∈ Icc 1 H)
    (hi : i ∈ support d r) (hl : l ∈ support d r) (j : ℕ) (p neg : Bool) :
    (frame m₀ ψ d r e i l j p neg M L ω t u).Scale B Q := by
  have hb : ((b*e:ℕ):ℝ) ≤ B := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Icc.mp he).2) (by positivity)).trans
      h.repeat_bound
  exact ⟨⟨h.large,index_valid (NeZero.pos b) (mem_Icc.mp hd).1 (mem_Icc.mp hr).1
    (mem_Icc.mp he).1 hi hl,h.length,h.width,h.cap,h.small hd,h.small hr,hb,
    h.index hd hr hi,h.index hd hr hl,h.left,h.right,h.freq,h.center,h.slope⟩,h.q,h.short⟩
theorem Budget.layer_bound (h : Budget m₀ b B L M t u ω H)
    (hd : d ∈ Icc 1 H) (hr : r ∈ Icc 1 H)
    (hi : i ∈ support d r) (hl : l ∈ support d r) (e : ℕ) (j : ZMod b) (p neg : Bool) :
    ‖layer m₀ ψ d r e i l j p neg‖ ≤ B^30 := by
  have hb := h.pos
  rw [layer]
  split
  case isFalse => rw [norm_zero]; positivity
  rw [norm_mul,norm_div,parity_norm,norm_ofNat,mul_one_div]
  apply (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans
  rw [norm_mul,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans (Select.mu_small e))).trans
  rw [batch,norm_mul,norm_mul,Select.turn_norm,one_mul]
  have ht : ‖Periodic.hat (ψ^3 : DirichletCharacter ℂ b) j‖ ≤ 1 :=
    Periodic.hat_le _ (ψ^3 : DirichletCharacter ℂ b).norm_le_one _
  apply (mul_le_of_le_one_left (norm_nonneg _) ht).trans
  rw [norm_mul]
  apply (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans
  rw [fixed,norm_mul,RCLike.norm_conj,show B^30=B^15*B^15 by ring]
  exact mul_le_mul (h.coeff hd hr hi) (h.coeff hd hr hl) (norm_nonneg _) (by positivity)
end GLPrime.Eisen.Quartic.Dual
end
end

-- Dual.Totals
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Dual
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter
variable {R T Y X B C x t u a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w v : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
variable {A B : ℕ} {neg p₀ : Bool}
open Adjoint (parity)
open Select (tag turn packet joint chord raised twist lift slot shift)
variable {M L Q P ω : ℝ} {p : Bool}
variable {m₀ : Datum} {H : ℕ} {B y : ℝ}
theorem Budget.price_sum {ι : Type*} {S : Finset ι} {F G : ι → ℂ}
    (h : Budget m₀ b B L M t u ω H) (a b : ℕ) (hc : (S.card:ℝ) ≤ B^a)
    (hd : ∀ i ∈ S, ‖F i/Q - G i/P‖ ≤ Frame.price B M b (-Frame.saving)) :
    ‖(∑ i ∈ S, F i)/Q - (∑ i ∈ S, G i)/P‖ ≤ Frame.price B M (a+b) (-Frame.saving) := by
  rw [sum_div,sum_div,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hd).trans
  rw [sum_const,nsmul_eq_mul]
  have := h.pos
  have := zero_lt_one.trans_le h.length
  apply (mul_le_mul_of_nonneg_right hc (by unfold Frame.price; positivity :
    0 ≤ Frame.price B M b (-Frame.saving))).trans_eq
  rw [Frame.price,Frame.price,pow_add]
  ring
variable [NeZero b]
theorem SizedAt.piece_diff (h : SizedAt m₀ b B L M t u ω H Q x)
    (h' : SizedAt m₀ b B L M t u ω H P y)
    (hd : d ∈ Icc 1 H) (hr : r ∈ Icc 1 H) (he : e ∈ Icc 1 H)
    (hi : i ∈ support d r) (hl : l ∈ support d r) (j : ZMod b) (p neg : Bool) :
    ‖layer m₀ ψ d r e i l j p neg *
        (frame m₀ ψ d r e i l j.val p neg M L ω t u).value Q / Q -
      layer m₀ ψ d r e i l j p neg *
        (frame m₀ ψ d r e i l j.val p neg M L ω t u).value P / P‖ ≤
      Frame.price B M 92 (-Frame.saving) := by
  rw [mul_div_assoc,mul_div_assoc,← mul_sub,norm_mul]
  have hh := (h.frame_bound ψ hd hr he hi hl j.val p neg).compare
    (h'.frame_bound ψ hd hr he hi hl j.val p neg) h.prices
  have := h.pos
  apply (mul_le_mul (h.layer_bound ψ hd hr hi hl e j p neg) hh (norm_nonneg _) (by positivity)).trans_eq
  rw [Frame.price,Frame.price]
  change B^30 * (B^62 * M^(-Frame.saving)) = _
  ring
theorem SizedAt.run_diff (h : SizedAt m₀ b B L M t u ω H Q x)
    (h' : SizedAt m₀ b B L M t u ω H P y)
    (hd : d ∈ Icc 1 H) (hr : r ∈ Icc 1 H) (he : e ∈ Icc 1 H) :
    ‖run m₀ ψ d r e M L ω t u Q / Q - run m₀ ψ d r e M L ω t u P / P‖ ≤
      Frame.price B M 99 (-Frame.saving) := by
  have hc : ((univ : Finset Bool).card:ℝ) ≤ B^1 := by simpa using h.large
  have hj : ((univ : Finset (ZMod b)).card:ℝ) ≤ B^1 := by simpa [ZMod.card] using h.base
  have hi := h.count hd hr
  unfold run
  apply h.price_sum 2 97 hi
  intro i hi'
  apply h.price_sum 2 95 hi
  intro l hl
  apply h.price_sum 1 94 hj
  intro j _
  apply h.price_sum 1 93 hc
  intro p _
  apply h.price_sum 1 92 hc
  exact fun neg _ => h.piece_diff ψ h' hd hr he hi' hl j p neg
theorem SizedAt.single_diff (h : SizedAt m₀ b B L M t u ω H Q x)
    (h' : SizedAt m₀ b B L M t u ω H P y) :
    ‖Select.surface m₀ ψ ⌊L*Q⌋₊ H (weightAt Q ω) x t u / Q -
      Select.surface m₀ ψ ⌊L*P⌋₊ H (weightAt P ω) y t u / P‖ ≤
    Frame.price B M 102 (-Frame.saving) := by
  have hc : ((Icc 1 H).card:ℝ) ≤ B^1 := by simpa [Nat.card_Icc] using h.level_le
  rw [link m₀ ψ (zero_le_one.trans h.width) (zero_lt_one.trans_le h.q) h.scale,
    link m₀ ψ (zero_le_one.trans h'.width) (zero_lt_one.trans_le h'.q) h'.scale,total,total]
  apply h.price_sum 1 101 hc
  intro d hd
  apply h.price_sum 1 100 hc
  intro r hr
  apply h.price_sum 1 99 hc
  exact fun _ he => h.run_diff ψ h' hd hr he
end GLPrime.Eisen.Quartic.Dual
end
end

-- Outer.Kernel
section
namespace GLPrime.Eisen.Quartic.Outer
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open scoped Real
noncomputable section
def envelope (a : ℝ) (z : ℂ) := cexp ((4-2*(a:ℂ))*z - 2*cexp (2*z))
def cost : ℝ := 1 + (Nat.factorial 13:ℝ)
theorem cost_one : 1 ≤ cost := le_add_of_nonneg_right (Nat.cast_nonneg _)
theorem cost_pos : 0 < cost := zero_lt_one.trans_le cost_one
variable {a : ℝ}
theorem surface_real (a x : ℝ) :
    envelope a x = (Real.exp ((4-2*a)*x - 2*Real.exp (2*x)):ℂ) := by
  simp only [envelope,ofReal_exp,ofReal_sub,ofReal_mul,ofReal_ofNat]
theorem strip_bound (ha : -10 ≤ a) (ha' : a ≤ 1) : AnalyticWeight (envelope a) cost := by
  refine ⟨cost_pos.le,fun z _ => ?_,fun z hz => ?_⟩
  · unfold envelope; fun_prop
  have hc : 1/2 ≤ Real.cos (2*z.im) := by
    apply le_trans _ Real.one_sub_sq_div_two_le_cos
    nlinarith [(abs_le.mp hz).1,(abs_le.mp hz).2]
  have hu : Real.exp (2*z.re) ≤ 2 * (cexp (2*z)).re := by
    rw [exp_re]
    simp only [re_ofNat,mul_re,mul_im,im_ofNat,zero_mul,sub_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left hc (Real.exp_pos (2*z.re)).le]
  have he : ((4-2*(a:ℂ))*z - 2*cexp (2*z)).re ≤ (4-2*a)*z.re - Real.exp (2*z.re) := by
    simp only [re_ofNat,mul_re,mul_im,sub_re,sub_im,ofReal_re,ofReal_im,im_ofNat,zero_mul,
      mul_zero,sub_zero]
    linarith
  rw [envelope,norm_exp,tail]
  apply (Real.exp_le_exp.mpr he).trans
  rcases le_total z.re 0 with h|h
  · rw [abs_of_nonpos h,neg_neg]
    apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le cost_one)
    rw [Real.exp_le_exp]
    nlinarith [Real.exp_pos (2*z.re)]
  rw [abs_of_nonneg h,← div_le_iff₀ (Real.exp_pos _),← Real.exp_sub]
  apply le_trans (b := Real.exp (2*z.re)^13 / Real.exp (Real.exp (2*z.re)))
  · rw [← Real.exp_nat_mul,← Real.exp_sub,Real.exp_le_exp]
    push_cast
    nlinarith
  have hh := Real.pow_div_factorial_le_exp _ (Real.exp_pos (2*z.re)).le (n:=13)
  rw [div_le_iff₀ (by positivity)] at hh
  rw [div_le_iff₀ (by positivity),mul_comm cost]
  exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (Real.exp_pos _).le)
def shifted (y : ℝ) (p : ℕ × ℕ) (x : ℝ) :=
  Real.log y + ((x - Real.log p.1) + (x - Real.log p.2))/2
theorem envelope_real (a w : ℝ) :
    (bellReal (Real.exp (2*w)):ℂ) = envelope a w * cexp (2*(a:ℂ)*w) := by
  rw [surface_real,← ofReal_ofNat (n:=2),← ofReal_mul,← ofReal_mul,← ofReal_exp,← ofReal_mul,
    bellReal,← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add]
  congr 2
  push_cast
  ring
end
end GLPrime.Eisen.Quartic.Outer
namespace GLPrime.Eisen.Quartic.Outer
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open scoped Real ComplexConjugate
noncomputable section
def mult (a y v : ℝ) := cexp (2*(a:ℂ)*Real.log y) * wave (2*π*v) (Real.log y)
def transfer (a t u v : ℝ) := spec (envelope a) v * factor a (-t) u (π*v)
def weight (a y : ℝ) (p : ℕ × ℕ) (x v : ℝ) :=
  spec (envelope a) v * wave (2*π*v) (shifted y p x) * cexp (2*(a:ℂ)*shifted y p x)
theorem mult_one {y : ℝ} (hy : 0 < y) (v : ℝ) : mult 1 y v = Dual.amp (2*π*v) y := by
  rw [mult,Dual.amp,ofReal_one,mul_one,two_mul,exp_add,← ofReal_exp,Real.exp_log hy,sq]
theorem mult_norm (a y v : ℝ) : ‖mult a y v‖ = Real.exp (2*a*Real.log y) := by
  rw [mult,norm_mul,wave_norm,mul_one,norm_exp]
  simp
theorem transfer_norm (a t u v : ℝ) :
    ‖transfer a t u v‖ = ‖spec (envelope a) v‖ * Real.exp (a^2) := by
  rw [transfer,norm_mul,factor_norm]
theorem phase_translate (x y z t u a r : ℝ) :
    wave (2*r) (z+(x+y)/2) * cexp (2*(a:ℂ)*(↑(z+(x+y)/2):ℂ)) *
      (conj (phase x t) * phase y u) =
    factor a (-t) u r * (cexp (2*(a:ℂ)*z) * wave (2*r) z) *
      (conj (phase (x-a) (t-r)) * phase (y-a) (u+r)) := by
  simp only [wave,phase,factor,← exp_conj,map_add,map_mul,map_pow,conj_ofReal,conj_I,
    map_neg,map_div₀,map_one,map_ofNat,← exp_add]
  push_cast
  congr 1
  ring
variable (m₀ : Datum) (h₀ : Mask)
theorem product_translate (a y : ℝ) (p : ℕ × ℕ) (x t u v : ℝ) :
    weight a y p x v * product (direct m₀ x t) (tinted m₀ h₀ x u) p =
      transfer a t u v * mult a y v *
      product (direct m₀ (x-a) (t-π*v)) (tinted m₀ h₀ (x-a) (u+π*v)) p := by
  simp only [product,tinted,Mask.apply,direct_eq,map_mul,weight,transfer,mult,shifted]
  rw [show 2*π*v = 2*(π*v) by ring]
  have he := phase_translate (x-Real.log p.1) (x-Real.log p.2) (Real.log y) t u a (π*v)
  rw [show x-Real.log p.1-a = x-a-Real.log p.1 by ring,
    show x-Real.log p.2-a = x-a-Real.log p.2 by ring] at he
  linear_combination spec (envelope a) v * conj (Band.constant m₀ p.1) * Band.constant m₀ p.2 * h₀.val p.2 * he
theorem position {c m n : ℕ} {R Q x : ℝ} (hc : 0 < c) (hm : 0 < m) (hn : 0 < n)
    (hq : 0 < Q) (hx : R=Real.exp x/Q) :
    Real.exp (2*shifted (c/Q) (m,n) x) = ((c:ℝ)*R)^2/(m*n:ℝ) := by
  rw [shifted,show ∀ a b d : ℝ, 2*(a+((x-b)+(x-d))/2) = 2*a+2*x-(b+d) from by
    intros; ring,Real.exp_sub,Real.exp_add,Real.exp_add,two_mul,two_mul,
    Real.exp_add,Real.exp_add]
  simp only [Real.exp_log (by positivity : 0 < (m:ℝ)),Real.exp_log (by positivity : 0 < (n:ℝ)),
    Real.exp_log (by positivity : 0 < (c:ℝ)/Q),hx]
  ring
theorem weight_inv {a : ℝ} (ha : -10 ≤ a) (ha' : a ≤ 1) (y : ℝ) (p : ℕ × ℕ) (x : ℝ) :
    (∫ v : ℝ, weight a y p x v) = bellReal (Real.exp (2*shifted y p x)) := by
  simp only [weight,integral_mul_const,← (strip_bound ha ha').inversion]
  exact (envelope_real a _).symm
end
end GLPrime.Eisen.Quartic.Outer
namespace GLPrime.Eisen.Quartic.Outer
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open scoped Real ComplexConjugate
noncomputable section
variable (m₀ : Datum) (h₀ : Mask) (b : ℕ)
def atom (c : ℕ) (a Q x t u : ℝ) (p : ℕ × ℕ) (v : ℝ) :=
  if p.1 ≡ p.2 [MOD b*c] then
    weight a (c/Q) p x v * product (direct m₀ x t) (tinted m₀ h₀ x u) p else 0
def ray (c : ℕ) (a Q x t u : ℝ) (v : ℝ) :=
  transfer a t u v * mult a (c/Q) v *
    corr (b*c) (direct m₀ (x-a) (t-π*v)) (tinted m₀ h₀ (x-a) (u+π*v))
variable {a R Q x : ℝ} {c : ℕ}
theorem weight_norm (a y : ℝ) (p : ℕ × ℕ) (x v : ℝ) :
    ‖weight a y p x v‖ = ‖spec (envelope a) v‖ * Real.exp (2*a*shifted y p x) := by
  rw [weight,norm_mul,norm_mul,wave_norm,mul_one,norm_exp]
  simp
theorem weight_int (ha : -10 ≤ a) (ha' : a ≤ 1) (y : ℝ) (p : ℕ × ℕ) (x : ℝ) :
    Integrable (weight a y p x) := by
  have hc : Continuous (weight a y p x) := by
    have := (strip_bound ha ha').spec_cont
    unfold weight wave
    fun_prop
  apply ((strip_bound ha ha').spec_int.norm.mul_const
    (Real.exp (2*a*shifted y p x))).mono' hc.aestronglyMeasurable
  exact .of_forall fun _ => (weight_norm _ _ _ _ _).le
theorem atom_int (ha : -10 ≤ a) (ha' : a ≤ 1) (c : ℕ) (Q x t u : ℝ) (p : ℕ × ℕ) :
    Integrable (atom m₀ h₀ b c a Q x t u p) := by
  unfold atom
  by_cases h : p.1 ≡ p.2 [MOD b*c]
  · simp only [ite_eq_left h]
    exact (weight_int ha ha' _ _ _).mul_const _
  simpa only [ite_eq_right h] using!
    (show Integrable (fun _ : ℝ => (0:ℂ)) from integrable_zero _ _ _)
theorem atom_norm (c : ℕ) (a Q x t u : ℝ) (p : ℕ × ℕ) (v : ℝ) :
    ‖atom m₀ h₀ b c a Q x t u p v‖ =
    ‖spec (envelope a) v‖ * Real.exp (a^2) * Real.exp (2*a*Real.log (c/Q)) *
      (if p.1 ≡ p.2 [MOD b*c] then ‖product (direct m₀ (x-a) t) (tinted m₀ h₀ (x-a) u) p‖ else 0) := by
  rw [atom]
  split
  · rw [product_translate,norm_mul,norm_mul,transfer_norm,mult_norm]
    simp only [product,norm_mul,norm_conj,tinted,Mask.apply,direct_eq,phase_norm]
  rw [norm_zero,mul_zero]
theorem atom_sum (c : ℕ) (a Q x t u : ℝ) :
    Summable (fun p => ∫ v : ℝ, ‖atom m₀ h₀ b c a Q x t u p v‖) := by
  simp_rw [atom_norm,integral_mul_const]
  apply Summable.mul_left
  apply Summable.of_nonneg_of_le _ _ (product_sum (direct_sum m₀ (x-a) t) (tinted_sum m₀ h₀ (x-a) u)).norm
  · intro p; split <;> positivity
  intro p
  split
  · exact le_rfl
  exact norm_nonneg _
theorem ray_eq (c : ℕ) (a Q x t u v : ℝ) :
    (∑' p, atom m₀ h₀ b c a Q x t u p v) = ray m₀ h₀ b c a Q x t u v := by
  rw [ray,corr,← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [atom]
  split
  · exact product_translate m₀ h₀ _ _ _ _ _ _ _
  rw [mul_zero]
theorem ray_int (ha : -10 ≤ a) (ha' : a ≤ 1) (c : ℕ) (Q x t u : ℝ) :
    Integrable (ray m₀ h₀ b c a Q x t u) := by
  have h := Z05.bulk_integrable _ (atom_int m₀ h₀ b ha ha' c Q x t u) (atom_sum m₀ h₀ b c a Q x t u)
  simp only [ray_eq] at h
  exact h
theorem ray_integral (ha : -10 ≤ a) (ha' : a ≤ 1) (hc : 0 < c)
    (hq : 0 < Q) (hx : R = Real.exp x/Q) (t u : ℝ) :
    (∫ v : ℝ, ray m₀ h₀ b c a Q x t u v) = Band.modulus m₀ h₀ b R x t u c := by
  simp_rw [← ray_eq]
  rw [← integral_tsum_of_summable_integral_norm (atom_int m₀ h₀ b ha ha' c Q x t u)
    (atom_sum m₀ h₀ b c a Q x t u),Band.modulus]
  apply tsum_congr
  rintro ⟨m,n⟩
  by_cases he : m ≡ n [MOD b*c]
  · simp only [atom,he,ite_true,Band.kernel,integral_mul_const,weight_inv ha ha']
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [product,tinted,Mask.apply,direct_zero]
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [product,tinted,Mask.apply,direct_zero]
    rw [position hc hm hn hq hx]
  simp [atom,he,Band.kernel]
end
end GLPrime.Eisen.Quartic.Outer
namespace GLPrime.Eisen.Quartic.Outer
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band Finset
open scoped Real ComplexConjugate
noncomputable section
def expense (k : ℕ) (v : ℝ) := tail v * height v ^ k
def tariff (k : ℕ) := ∫ v : ℝ, expense k v
theorem expense_nn (k : ℕ) (v : ℝ) : 0 ≤ expense k v :=
  mul_nonneg (tail_nn v) (pow_nonneg (height_pos _).le _)
theorem tariff_nn (k : ℕ) : 0 ≤ tariff k := integral_nonneg (expense_nn k)
theorem expense_int (k : ℕ) : Integrable (expense k) := by
  have hm := (tail_int.comp_mul_left' (by norm_num : (1/2:ℝ) ≠ 0)).const_mul
    (2^k * (↑(Nat.factorial k):ℝ) * Real.exp (1/2))
  have hc : Continuous (expense k) := by unfold expense tail height; fun_prop
  apply hm.mono' hc.aestronglyMeasurable
  refine .of_forall fun v => ?_
  have hp := height_pos v
  have h := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ height v / 2) k
  rw [div_le_iff₀ (by positivity),div_pow,div_le_iff₀ (by positivity)] at h
  rw [Real.norm_of_nonneg (expense_nn _ _),expense]
  apply (mul_le_mul_of_nonneg_left h (tail_nn v)).trans_eq
  unfold tail height
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  rw [show -|v| = 1/2 + -(1/2 * |v|) - (1+|v|)/2 by ring,Real.exp_sub,Real.exp_add]
  field_simp
theorem integral_bound {F : ℝ → ℂ} {A : ℝ} {k : ℕ}
    (h : ∀ v, ‖F v‖ ≤ A * expense k v) :
    ‖∫ v, F v‖ ≤ A * tariff k := by
  rw [tariff,← integral_const_mul]
  exact norm_integral_le_of_norm_le ((expense_int k).const_mul _) (.of_forall h)
end
end GLPrime.Eisen.Quartic.Outer
end

-- Outer.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Outer
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v Q P M L y a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w H : ℕ}
variable (m₀ : Datum) [NeZero b] (ψ : DirichletCharacter ℂ b)
def sector (R x t u : ℝ) (c : ℕ) :=
  if b^2 ∣ c then ∑ k ∈ b.divisors, Select.mu k / (k:ℂ) *
    Band.modulus m₀ (Select.base ψ) (b^2/k) ((b:ℝ)^2 * R) x t u (c/b^2) else 0
def combined (R x t u : ℝ) :=
  ∑ k ∈ b.divisors, Select.mu k / (k:ℂ) *
    Band.aggregate m₀ (Select.base ψ) (b^2/k) ((b:ℝ)^2 * R) x t u
lemma sector_sum (R x t u : ℝ) :
    HasSum (sector m₀ ψ R x t u) (combined m₀ ψ R x t u) := by
  have hb := pow_pos (NeZero.pos b) 2
  have hI : Function.Injective (fun c => b^2*c) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hb h
  apply (hI.hasSum_iff (f:=sector m₀ ψ R x t u) (fun n hn => ?_)).mp
  · simp only [Function.comp_def,sector,dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ hb]
    exact hasSum_sum (fun k _ => (modulus_sum m₀ (Select.base ψ) (b^2/k)
        ((b:ℝ)^2*R) x t u).hasSum.mul_left (Select.mu k / (k:ℂ)))
  rw [sector,ite_eq_right (show ¬ b^2 ∣ n from by
    rintro ⟨v,rfl⟩; exact hn ⟨v,rfl⟩)]
lemma sector_zero (R x t u : ℝ) : sector m₀ ψ R x t u 0 = 0 := by
  simp [sector,Band.modulus,Band.kernel,bellReal]
def part (c : ℕ) (a Q x t u v : ℝ) :=
  transfer a t u v * mult a (c/Q) v *
    Select.chosen m₀ ψ c (x-a) (t-π*v) (u+π*v)
lemma part_eq (hq : 0 < Q) (c : ℕ) (a x t u v : ℝ) :
    part m₀ ψ c a Q x t u v =
    if b^2 ∣ c then ∑ k ∈ b.divisors, Select.mu k / (k:ℂ) *
      ray m₀ (Select.base ψ) (b^2/k) (c/b^2) a (Q/(b:ℝ)^2) x t u v else 0 := by
  rw [part,Select.chosen]
  split
  next h =>
    have hb := NeZero.pos b
    have ht : (↑(c/b^2:ℕ):ℝ)/(Q/(b:ℝ)^2) = c/Q := by
      rw [Nat.cast_div h (by positivity),Nat.cast_pow]
      field_simp
    rw [Select.choose,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have he : b^2/k * (c/b^2) = c/k := by
      rw [Nat.div_mul_right_comm (Select.drop (dvd_refl _) (Nat.dvd_of_mem_divisors hk)),
        Nat.mul_div_cancel' h]
    rw [ray,ht,he,tinted]
    ring
  rw [mul_zero]
lemma part_int (ha : -10 ≤ a) (ha' : a ≤ 1) (hq : 0 < Q) (c : ℕ) (x t u : ℝ) :
    Integrable (part m₀ ψ c a Q x t u) := by
  change Integrable (fun v => part m₀ ψ c a Q x t u v)
  simp_rw [part_eq m₀ ψ hq]
  by_cases h : b^2 ∣ c
  · simp only [ite_eq_left h]
    exact integrable_finsetSum _ fun k _ =>
      (ray_int _ _ _ ha ha' _ _ _ _ _).const_mul _
  simp [h]
lemma part_integral (ha : -10 ≤ a) (ha' : a ≤ 1) (hc : 0 < c)
    (hq : 0 < Q) (x t u : ℝ) :
    (∫ v : ℝ, part m₀ ψ c a Q x t u v) = sector m₀ ψ (Real.exp x/Q) x t u c := by
  simp_rw [part_eq m₀ ψ hq]
  rw [sector]
  by_cases h : b^2 ∣ c
  · have hb := NeZero.pos b
    simp only [ite_eq_left h]
    rw [integral_finsetSum _ (fun k _ =>
      (ray_int _ _ _ ha ha' _ _ _ _ _).const_mul _)]
    have hq' : 0 < Q / (b:ℝ)^2 := by positivity
    have hx : (b:ℝ)^2*(Real.exp x/Q) = Real.exp x/(Q/(b:ℝ)^2) := by field_simp
    refine sum_congr rfl fun k hk => ?_
    rw [integral_const_mul,ray_integral _ _ _ ha ha' (Nat.div_pos
      (Nat.le_of_dvd hc h) (by positivity)) hq' hx]
  simp [h]
end GLPrime.Eisen.Quartic.Outer
end
end

-- Outer.Scales
section
namespace GLPrime.Eisen.Quartic.Outer
open Complex Band
noncomputable section
def η : ℝ := 1/10000000000
theorem η_pos : 0 < η := by norm_num [η]
def gate (L : ℝ) := ⌈L^32⌉₊
structure Zone (Y L Q x : ℝ) : Prop where
  pos : 1 ≤ Y
  low : 2 ≤ L
  length : L = Y^η
  q : 1 ≤ Q
  ratio : Y ≤ L^2 * Q
  upper : L*Q ≤ Y
  scale : Y = Q^3/Real.exp x
variable {Y L Q x : ℝ}
namespace Zone
theorem l (h : Zone Y L Q x) : 1 ≤ L := one_le_two.trans h.low
theorem Y_pos (h : Zone Y L Q x) : 0 < Y := zero_lt_one.trans_le h.pos
theorem L_pos (h : Zone Y L Q x) : 0 < L := zero_lt_one.trans_le h.l
theorem Q_pos (h : Zone Y L Q x) : 0 < Q := zero_lt_one.trans_le h.q
theorem q_bound (h : Zone Y L Q x) : Q ≤ Y :=
  (le_mul_of_one_le_left h.Q_pos.le h.l).trans h.upper
theorem Y_eq (h : Zone Y L Q x) : Y * Real.exp x = Q^3 := (eq_div_iff (Real.exp_pos _).ne').mp h.scale
theorem long (h : Zone Y L Q x) : L^64 ≤ Y := by
  rw [h.length,← Real.rpow_mul_natCast h.Y_pos.le]
  exact (Real.rpow_le_rpow_of_exponent_le h.pos
    (by norm_num [η] : η * (↑(64:ℕ):ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
theorem q_long (h : Zone Y L Q x) : L^62 ≤ Q := by
  apply le_of_mul_le_mul_left _ (pow_pos h.L_pos 2)
  rw [← pow_add]
  exact h.long.trans h.ratio
theorem gate_long (_h : Zone Y L Q x) : L^16 ≤ Real.sqrt (gate L) := by
  have he : L^32 ≤ (gate L:ℝ) := Nat.le_ceil _
  apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
  rwa [← pow_mul]
theorem gate_size (h : Zone Y L Q x) : (gate L:ℝ) ≤ 2*L^32 := by
  have he := one_le_pow₀ (n:=32) h.l
  exact (Nat.ceil_lt_add_one (zero_le_one.trans he)).le.trans (by linarith)
theorem wide (h : Zone Y L Q x) : gate L ≤ ⌊L*Q⌋₊ := by
  rw [Nat.le_floor_iff (mul_nonneg h.L_pos.le h.Q_pos.le)]
  exact h.gate_size.trans (mul_le_mul h.low
    ((pow_le_pow_right₀ h.l (by decide : 32 ≤ 62)).trans h.q_long)
    (pow_nonneg h.L_pos.le _) h.L_pos.le)
theorem small (h : Zone Y L Q x) : L^2 ≤ Q :=
  (pow_le_pow_right₀ h.l (by decide : 2 ≤ 62)).trans h.q_long
theorem R_low (h : Zone Y L Q x) : 1 ≤ Real.exp x/Q := by
  have hq := h.Q_pos
  rw [le_div_iff₀ hq,one_mul]
  apply le_of_mul_le_mul_left _ h.Y_pos
  rw [h.Y_eq]
  apply (mul_le_mul_of_nonneg_right h.ratio hq.le).trans
  rw [mul_assoc,← sq]
  exact (mul_le_mul_of_nonneg_right h.small (sq_nonneg _)).trans_eq (by ring)
theorem R_high (h : Zone Y L Q x) : Real.exp x/Q * L ≤ Q := by
  have hq := h.Q_pos
  rw [div_mul_eq_mul_div,div_le_iff₀ hq]
  apply le_of_mul_le_mul_left _ h.Y_pos
  rw [← mul_assoc,h.Y_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_right h.upper (mul_nonneg hq.le hq.le))
  exact le_of_eq (by ring)
theorem R_bound (h : Zone Y L Q x) : Real.exp x/Q ≤ Q :=
  (le_mul_of_one_le_right (zero_le_one.trans h.R_low) h.l).trans h.R_high
theorem X_high (h : Zone Y L Q x) : Real.exp x ≤ Y^2 := by
  have he := (div_le_iff₀ h.Q_pos).mp h.R_bound
  rw [sq]
  exact he.trans (mul_self_le_mul_self h.Q_pos.le h.q_bound)
theorem main_scale (h : Zone Y L Q x) :
    Real.exp 1 * Y = Q^3/Real.exp (x-1) := by
  rw [Real.exp_sub,div_div_eq_mul_div,h.scale]
  ring
end Zone
end
end GLPrime.Eisen.Quartic.Outer
namespace GLPrime.Eisen.Quartic.Outer
open Complex GLPrime.Smooth GLPrime.Smooth.Smoothed Band Filter GLPrime.Eisen.Quartic.Dual
open scoped Real
noncomputable section
def bandwidth (t u : ℝ) := 1 + |t| + |u| + 2*π
theorem bandwidth_pos (t u : ℝ) : 0 < bandwidth t u := by unfold bandwidth; positivity
def load (t u v : ℝ) := bandwidth t u * height v
theorem band_one (t u : ℝ) : 1 ≤ bandwidth t u := by
  unfold bandwidth
  linarith [abs_nonneg t,abs_nonneg u,Real.pi_pos]
theorem load_one (t u v : ℝ) : 1 ≤ load t u v :=
  one_le_mul_of_one_le_of_one_le (band_one _ _) (height_one _)
theorem load_pos (t u v : ℝ) : 0 < load t u v := zero_lt_one.trans_le (load_one _ _ _)
theorem load_freq (t u v : ℝ) : |2*π*v| ≤ load t u v := by
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2*π),load,height]
  apply mul_le_mul _ (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (bandwidth_pos _ _).le
  unfold bandwidth
  linarith [abs_nonneg t,abs_nonneg u]
theorem load_left (t u v : ℝ) : 1+|t-π*v| ≤ load t u v := by
  apply (add_le_add le_rfl (abs_sub _ _)).trans
  rw [abs_mul,abs_of_pos Real.pi_pos,load,height,mul_add,mul_one]
  rw [← add_assoc]
  apply add_le_add _ (mul_le_mul_of_nonneg_right _ (abs_nonneg _)) <;>
    unfold bandwidth <;> linarith [abs_nonneg t,abs_nonneg u,Real.pi_pos]
theorem load_right (t u v : ℝ) : 1+|u+π*v| ≤ load t u v := by
  apply (add_le_add le_rfl (abs_add_le _ _)).trans
  rw [abs_mul,abs_of_pos Real.pi_pos,load,height,mul_add,mul_one]
  rw [← add_assoc]
  apply add_le_add _ (mul_le_mul_of_nonneg_right _ (abs_nonneg _)) <;>
    unfold bandwidth <;> linarith [abs_nonneg t,abs_nonneg u,Real.pi_pos]
theorem load_pair (t u v : ℝ) : Trim.size (t-π*v) (u+π*v) ≤ 2*load t u v^9 := by
  rw [Trim.size,two_mul]
  exact add_le_add (pow_le_pow_left₀ (height_pos _).le (load_left _ _ _) _)
    (pow_le_pow_left₀ (height_pos _).le (load_right _ _ _) _)
structure Rates (m₀ : Datum) (C : ℝ) : Prop where
  constant : 64 ≤ C
  e : Real.exp 1 ≤ C
  center : momentCost 0 ≤ C
  slope : momentCost 1 ≤ C
  prices : ∀ D, C ≤ D → Dual.Frame.Prices m₀ D
theorem rates_exist (m₀ : Datum) : ∃ C, Rates m₀ C := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (Dual.Frame.prices_eventually m₀)
  have he : ∀ᶠ C : ℝ in atTop, Rates m₀ C := by
    filter_upwards [eventually_ge_atTop 64,eventually_ge_atTop (Real.exp 1),
      eventually_ge_atTop (momentCost 0),eventually_ge_atTop (momentCost 1),
      eventually_ge_atTop A] with C hc he h₀ h₁ ha
    exact ⟨hc,he,h₀,h₁,fun D h => hA D (ha.trans h)⟩
  exact he.exists
variable {m₀ : Datum} {b : ℕ} {C Y L Q x : ℝ}
def bound (C L t u v : ℝ) := C * load t u v * L^192
theorem Rates.one (h : Rates m₀ C) : 1 ≤ C := le_trans (by norm_num) h.constant
theorem Rates.pos (h : Rates m₀ C) : 0 < C := zero_lt_one.trans_le h.one
theorem Rates.mul (hc : Rates m₀ C) (hb : 0 < b) : Rates m₀ (C*b) := by
  have he : C ≤ C*b := le_mul_of_one_le_right hc.pos.le (by exact_mod_cast hb)
  exact ⟨hc.constant.trans he,hc.e.trans he,hc.center.trans he,hc.slope.trans he,
    fun D h => hc.prices D (he.trans h)⟩
theorem Zone.sized (h : Zone Y L Q x) (hc : Rates m₀ C) (hb : 2*(b:ℝ) ≤ C) (t u v : ℝ) :
    SizedAt m₀ b (bound C L t u v) L (Real.exp 1 * Y) (t-π*v) (u+π*v) (2*π*v) (gate L) Q (x-1) := by
  have hq := h.Q_pos
  have hl := h.L_pos
  have hw := load_pos t u v
  have ha : C ≤ C * load t u v := le_mul_of_one_le_right hc.pos.le (load_one _ _ _)
  have he : C * load t u v ≤ bound C L t u v :=
    le_mul_of_one_le_right (mul_nonneg hc.pos.le hw.le) (one_le_pow₀ h.l)
  have hh := ha.trans he
  have hΛ := (le_mul_of_one_le_left hw.le hc.one).trans he
  have hℓ : L ≤ bound C L t u v :=
    (le_self_pow₀ h.l (by decide : 192 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) (hc.one.trans ha))
  have hH := (pow_le_pow_left₀ (Nat.cast_nonneg _) h.gate_size 6)
  have hM : 1 ≤ Real.exp 1 * Y := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp zero_le_one) h.pos
  refine ⟨⟨hc.prices _ hh,h.l,(by linarith [Nat.cast_nonneg (α:=ℝ) b]),?_,hℓ,hM,?_,(load_left _ _ _).trans hΛ,
    (load_right _ _ _).trans hΛ,(load_freq _ _ _).trans hΛ,hc.center.trans hh,
    hc.slope.trans hh⟩,h.q,?_,h.main_scale,h.wide⟩
  · apply le_trans (mul_le_mul_of_nonneg_left h.gate_size (Nat.cast_nonneg _))
    rw [← mul_assoc,mul_comm (b:ℝ)]
    exact mul_le_mul (hb.trans ha) (pow_le_pow_right₀ h.l (by decide : 32 ≤ 192))
      (by positivity) (hc.pos.le.trans ha)
  · apply hH.trans
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_right (show (2:ℝ)^6 ≤ C * load t u v from
      (by norm_num : (2:ℝ)^6 ≤ 64).trans (hc.constant.trans ha)) (by positivity)
  apply (mul_le_mul_of_nonneg_left h.ratio (Real.exp_pos _).le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hc.e.trans ha)
    (pow_le_pow_right₀ h.l (by decide : 2 ≤ 192)) (sq_nonneg _) (hc.pos.le.trans ha)) hq.le
end
end GLPrime.Eisen.Quartic.Outer
end

-- Outer.Head
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Outer
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v Q P M L y a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w H : ℕ}
variable (m₀ : Datum) [NeZero b] (ψ : DirichletCharacter ℂ b)
def head (L Q x t u : ℝ) (v : ℝ) :=
  transfer 1 t u v *
    Select.average m₀ ψ ⌊L*Q⌋₊ (Dual.weightAt Q (2*π*v)) (x-1) (t-π*v) (u+π*v)
def headSum (L Q x t u : ℝ) :=
  ∑ c ∈ Icc 1 ⌊L*Q⌋₊, sector m₀ ψ (Real.exp x/Q) x t u c
variable {L Q x t u : ℝ}
theorem head_eq (hq : 0 < Q) (L x t u v : ℝ) :
    head m₀ ψ L Q x t u v = ∑ c ∈ Icc 1 ⌊L*Q⌋₊, part m₀ ψ c 1 Q x t u v := by
  rw [head,Select.average,mul_sum]
  apply sum_congr rfl
  intro c hc
  have hp : 0 < c := (mem_Icc.mp hc).1
  rw [Dual.weightAt,part,mult_one (by positivity : 0 < (c:ℝ)/Q),
    mul_assoc (transfer _ _ _ _)]
theorem head_int (hq : 0 < Q) (L x t u : ℝ) : Integrable (head m₀ ψ L Q x t u) := by
  rw [show head m₀ ψ L Q x t u = fun v => ∑ c ∈ Icc 1 ⌊L*Q⌋₊, part m₀ ψ c 1 Q x t u v from
    funext (head_eq m₀ ψ hq L x t u)]
  exact integrable_finsetSum _ (fun c _ => part_int m₀ ψ (by norm_num) le_rfl hq c x t u)
theorem head_integral (hq : 0 < Q) (L x t u : ℝ) :
    (∫ v : ℝ, head m₀ ψ L Q x t u v) = headSum m₀ ψ L Q x t u := by
  simp_rw [head_eq m₀ ψ hq]
  rw [integral_finsetSum _ (fun c _ => part_int m₀ ψ (by norm_num) le_rfl hq c x t u)]
  exact sum_congr rfl (fun _ hc => part_integral m₀ ψ (by norm_num) le_rfl (mem_Icc.mp hc).1 hq _ _ _ )
omit [NeZero b] in
lemma Zone.x_large (h : Zone Y L Q x) : 4 ≤ x := by
  have hx : Q ≤ Real.exp x := (one_le_div h.Q_pos).mp h.R_low
  rw [← Real.exp_le_exp]
  apply le_trans _ (h.q_long.trans hx)
  have ht : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le ht 4).trans
    ((by norm_num : (3:ℝ)^4 ≤ 2^62).trans
      (pow_le_pow_left₀ (by norm_num) h.low _))
omit [NeZero b] in
lemma Zone.N_pos (h : Zone Y L Q x) : 0 < ⌊L*Q⌋₊ :=
  (Nat.le_floor_iff (mul_nonneg h.L_pos.le h.Q_pos.le)).mpr
    (by simpa using one_le_mul_of_one_le_of_one_le h.l h.q)
omit [NeZero b] in
lemma linear_weight (hl : 0 < L) (hq : 0 < Q) (ω : ℝ) :
    Trim.Linear ⌊L*Q⌋₊ (L/Q) (Dual.weightAt Q ω) := by
  intro c hc hlq
  have he := (Nat.le_floor_iff (mul_nonneg hl.le hq.le)).mp hlq
  rw [Dual.weightAt,Dual.amp,norm_mul,wave_norm,mul_one,norm_pow,norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity),div_pow]
  field_simp
  exact he.trans_eq (mul_comm _ _)
end GLPrime.Eisen.Quartic.Outer
end
end

-- Outer.Clip
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Outer
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v Q P M L y a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w H : ℕ}
variable (m₀ : Datum) [NeZero b] (ψ : DirichletCharacter ℂ b)
variable {D : ℝ} {m₀ : Datum}
def single (m₀ : Datum) (H : ℕ) (L t u ω Q x : ℝ) :=
  Select.surface m₀ ψ ⌊L*Q⌋₊ H (Dual.weightAt Q ω) x t u
def initial (m₀ : Datum) (L Q x t u ω : ℝ) :=
  Select.average m₀ ψ ⌊L*Q⌋₊ (Dual.weightAt Q ω) x t u
omit [NeZero b] in
theorem Zone.decay (h : Zone Y L Q x) :
    (L^192)^102 * (Real.exp 1 * Y)^(-Dual.Frame.saving) ≤ 1/L := by
  have hm := mul_pos (Real.exp_pos 1) h.Y_pos
  rw [Real.rpow_neg hm.le,← div_eq_mul_inv,div_le_div_iff₀ (Real.rpow_pos_of_pos hm _) h.L_pos,one_mul,← pow_mul,
    ← pow_succ]
  apply le_trans _ (Real.rpow_le_rpow h.Y_pos.le
    (le_mul_of_one_le_left h.Y_pos.le (Real.one_le_exp zero_le_one)) Dual.Frame.saving_pos.le)
  rw [h.length,← Real.rpow_mul_natCast h.Y_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le h.pos (by norm_num [η,Dual.Frame.saving])
theorem Zone.retained (h : Zone Y L Q x) (h' : Zone Y L P y) (hc : Rates m₀ C) (hb : 2*(b:ℝ) ≤ C) (t u v : ℝ) :
    ‖single ψ m₀ (gate L) L (t-π*v) (u+π*v) (2*π*v) Q (x-1) / Q -
      single ψ m₀ (gate L) L (t-π*v) (u+π*v) (2*π*v) P (y-1) / P‖ ≤
      C^102 * load t u v^102 / L := by
  apply ((h.sized hc hb t u v).single_diff ψ (h'.sized hc hb t u v)).trans
  rw [Dual.Frame.price,bound,mul_pow,mul_pow,mul_assoc _ ((L^192)^102)]
  exact (mul_le_mul_of_nonneg_left h.decay (by
    have := hc.pos; have := load_pos t u v; positivity)).trans_eq (by ring)
omit [NeZero b] in
theorem Zone.cost (h : Zone Y L Q x) (hc : 0 ≤ D) (t u : ℝ) :
    D*(L/Q) * (⌊L*Q⌋₊:ℝ)^η * (⌊L*Q⌋₊:ℝ)^2 * Trim.size t u ≤
      Real.sqrt (gate L) * (D*Trim.size t u/L * Q) := by
  have hp := (Trim.size_pos t u).le
  have hl := h.L_pos
  have hq := h.Q_pos
  have hn := Nat.floor_le (mul_nonneg hl.le hq.le)
  have he : (⌊L*Q⌋₊:ℝ)^η ≤ L :=
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (hn.trans h.upper) η_pos.le).trans_eq h.length.symm
  apply le_trans (b := D*(L/Q)*L*(L*Q)^2*Trim.size t u)
  · gcongr
  apply le_trans (b := L^5 * (D*Trim.size t u/L * Q))
  · exact le_of_eq (by field_simp)
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ h.l (by decide : 5 ≤ 16)).trans h.gate_long) (by positivity)
theorem Zone.initial_bound (h : Zone Y L Q x) (hi : Select.Suitable m₀ b)
    (hc : 0 ≤ D) (hd : Trim.Clipping m₀ η D) (t u ω : ℝ) :
    ‖initial ψ m₀ L Q (x-1) t u ω/Q - single ψ m₀ (gate L) L t u ω Q (x-1)/Q‖ ≤
      D*b*Trim.size t u/L := by
  have hq := h.Q_pos
  have hl := h.L_pos
  have hs := hd ψ hi h.N_pos h.wide (linear_weight hl hq ω) (div_nonneg hl.le hq.le)
    (by linarith [h.x_large] : 0 ≤ x-1) t u
  have hg : 1 ≤ gate L := by
    have hp := (pow_pos hl 16).trans_le h.gate_long
    exact Nat.pos_of_ne_zero fun e => by simp [e] at hp
  rw [max_eq_right hg] at hs
  rw [← sub_div,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hq,div_le_iff₀ hq]
  refine hs.trans ?_
  rw [div_le_iff₀' ((pow_pos hl 16).trans_le h.gate_long)]
  apply le_trans _ (h.cost (mul_nonneg hc (Nat.cast_nonneg b)) t u)
  exact le_of_eq (by ring)
end GLPrime.Eisen.Quartic.Outer
end
end

-- Outer.Initial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Outer
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v Q P M L y a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w H : ℕ}
variable (m₀ : Datum) [NeZero b] (ψ : DirichletCharacter ℂ b)
variable {D : ℝ} {m₀ : Datum}
theorem Zone.clipped (h : Zone Y L Q x) (hi : Select.Suitable m₀ b) (hc : 0 ≤ D) (hd : Trim.Clipping m₀ η D)
    (t u v : ℝ) :
    ‖initial ψ m₀ L Q (x-1) (t-π*v) (u+π*v) (2*π*v)/Q -
      single ψ m₀ (gate L) L (t-π*v) (u+π*v) (2*π*v) Q (x-1)/Q‖ ≤
      D*b*(2*load t u v^102)/L := by
  apply (h.initial_bound ψ hi hc hd _ _ _).trans
  apply div_le_div_of_nonneg_right _ h.L_pos.le
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc (Nat.cast_nonneg _))
  exact (load_pair _ _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (load_one _ _ _) (by decide)) (by norm_num))
theorem Zone.raw_compare (h : Zone Y L Q x) (hi : Select.Suitable m₀ b) (h' : Zone Y L P y)
    (hc : Rates m₀ C) (hb : 2*(b:ℝ) ≤ C) (hd : 0 ≤ D) (hD : Trim.Clipping m₀ η D) (t u v : ℝ) :
    ‖initial ψ m₀ L Q (x-1) (t-π*v) (u+π*v) (2*π*v)/Q -
      initial ψ m₀ L P (y-1) (t-π*v) (u+π*v) (2*π*v)/P‖ ≤
      (4*(D*b) + C^102)*load t u v^102/L := by
  have h₁ := h.clipped ψ hi hd hD t u v
  have h₂ := h.retained ψ h' hc hb t u v
  have h₃ := h'.clipped ψ hi hd hD t u v
  rw [norm_sub_rev] at h₃
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  apply (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₂ h₃))).trans_eq
  ring
def money (C D : ℝ) := 2 * Outer.cost * Real.exp 1 * (4*D+C^102)
theorem Zone.head_compare (h : Zone Y L Q x) (hi : Select.Suitable m₀ b) (h' : Zone Y L P y)
    (hc : Rates m₀ C) (hb : 2*(b:ℝ) ≤ C) (hd : 0 ≤ D) (hD : Trim.Clipping m₀ η D) (t u v : ℝ) :
    ‖head m₀ ψ L Q x t u v/Q - head m₀ ψ L P y t u v/P‖ ≤
      money C (D*b) * bandwidth t u^102 / L * expense 102 v := by
  have ht : ‖transfer 1 t u v‖ ≤ 2*Outer.cost * tail v * Real.exp 1 := by
    rw [transfer_norm,one_pow]
    exact mul_le_mul_of_nonneg_right
      ((strip_bound (by norm_num) le_rfl).spec_bound v) (Real.exp_pos _).le
  rw [head,head,mul_div_assoc,mul_div_assoc,← mul_sub,norm_mul]
  have hp := cost_pos
  have ht' := tail_nn v
  apply (mul_le_mul ht (h.raw_compare ψ hi h' hc hb hd hD t u v) (norm_nonneg _) (by positivity)).trans_eq
  rw [money,load,expense,mul_pow]
  ring
omit [NeZero b] in
theorem head_price (m₀ : Datum) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b),
      Select.Suitable m₀ b → ∀ ⦃Y L Q P x y : ℝ⦄, Zone Y L Q x → Zone Y L P y → ∀ t u : ℝ,
      ‖headSum m₀ ψ L Q x t u/Q - headSum m₀ ψ L P y t u/P‖ ≤
        A * b^102 * bandwidth t u^102 / L := by
  obtain ⟨C,hc⟩ := rates_exist m₀
  obtain ⟨D,hd,hD⟩ := Trim.clipping m₀ η_pos (by norm_num [η])
  have hτ := tariff_nn 102
  have h₀ := cost_pos
  have h₁ := hc.pos
  refine ⟨money C D * tariff 102,by unfold money; positivity,?_⟩
  intro b _ ψ hi Y L Q P x y h h' t u
  have hb := NeZero.pos b
  have hb' : 2*(b:ℝ) ≤ C*b :=
    mul_le_mul_of_nonneg_right (by linarith [hc.constant]) (Nat.cast_nonneg _)
  rw [← head_integral m₀ ψ h.Q_pos,← head_integral m₀ ψ h'.Q_pos,← integral_div,← integral_div,
    ← integral_sub ((head_int m₀ ψ h.Q_pos _ _ _ _).div_const _)
      ((head_int m₀ ψ h'.Q_pos _ _ _ _).div_const _)]
  have hΛ := bandwidth_pos t u
  have hl := h.L_pos
  have hm : money (C*b) (D*b) ≤ money C D * b^102 := by
    rw [money,money,mul_assoc _ (4*D+C^102),add_mul,mul_pow,mul_assoc (4:ℝ)]
    have hb1 : (b:ℝ) ≤ (b:ℝ)^102 := le_self_pow₀ (by exact_mod_cast hb) (by decide)
    gcongr
  apply (integral_bound (h.head_compare ψ hi h' (hc.mul hb) hb' hd.le hD t u)).trans
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm (by positivity)) hl.le) hτ).trans_eq (by ring)
end GLPrime.Eisen.Quartic.Outer
end
end

-- Outer.Dyadic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Outer
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v Q P M L y a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w H : ℕ}
variable (m₀ : Datum) [NeZero b] (ψ : DirichletCharacter ℂ b)
omit [NeZero b] in
lemma jump (hf : HasSum f z) (hf₀ : f 0 = 0) (hn : 0 < N) (F : ℕ → ℝ)
    (hF : ∀ n, 0 < n → 0 ≤ F n) (h₂ : ∀ n, 0 < n → 2*F (2*n) ≤ F n)
    (h : ∀ n, 0 < n → ‖∑ c ∈ Ioc n (2*n), f c‖ ≤ F n) :
    ‖z - ∑ c ∈ Icc 1 N, f c‖ ≤ 2 * F N := by
  let g (n : ℕ) := ∑ c ∈ range (n+1), f c
  have hd (n : ℕ) (hp : 0 < n) : ‖g (2*n)-g n‖ ≤ F n := by
    have he : Ioc n (2*n) = Ico (n+1) (2*n+1) := by
      ext; rw [mem_Ioc,mem_Ico]; omega
    simpa only [g,he,sum_Ico_eq_sub f (show n+1 ≤ 2*n+1 by omega)] using h n hp
  have hz : g N = ∑ c ∈ Icc 1 N, f c := by
    have he : Icc 1 N = Ico 1 (N+1) := by ext; rw [mem_Icc,mem_Ico]; omega
    rw [he,sum_Ico_eq_sub _ (by omega),sum_range_one,hf₀,sub_zero]
  have hh (k : ℕ) : ‖g (2^k*N) - g N‖ + 2*F (2^k*N) ≤ 2*F N := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : 0 < 2^k*N := by positivity
      rw [pow_succ',mul_assoc]
      have h₁ := norm_sub_le_norm_sub_add_norm_sub (g (2*(2^k*N))) (g (2^k*N)) (g N)
      linarith [hd _ hp,h₂ _ hp]
  have ht : Tendsto (fun k : ℕ => 2^k*N+1) atTop atTop := by
    refine tendsto_atTop_mono (f:=id) (fun k => ?_) tendsto_id
    have hb := (Nat.lt_pow_self (n:=k) (by decide : 1 < 2)).le
    exact (hb.trans (Nat.le_mul_of_pos_right _ hn)).trans (Nat.le_succ _)
  rw [← hz]
  exact le_of_tendsto (((hf.tendsto_sum_nat.comp ht).sub_const (g N)).norm)
    (.of_forall fun k => (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (hF _ (by positivity : 0 < 2^k*N)))).trans (hh k))
def toll (Q : ℝ) (n : ℕ) :=
  (Q / (n:ℝ))^20 / n * ((2*n:ℕ):ℝ)^2 * ((2*n:ℕ):ℝ)^η
omit [NeZero b] in
lemma toll_nn (Q : ℝ) (n : ℕ) : 0 ≤ toll Q n := by unfold toll; positivity
omit [NeZero b] in
lemma toll_double (Q : ℝ) (n : ℕ) : 2*toll Q (2*n) ≤ toll Q n := by
  have he : (2:ℝ)^η ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num [η] : η ≤ 1)).trans_eq (Real.rpow_one _)
  simp only [toll,Nat.cast_mul,Nat.cast_ofNat]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ 2*n)]
  apply le_trans (b := 2*((Q/(2*n:ℝ))^20 / (2*n:ℝ) * (2*(2*n):ℝ)^2 *
    (2*(2*n:ℝ)^η)))
  · gcongr
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · simp
  field_simp
  exact le_mul_of_one_le_left (by positivity) (by norm_num)
end GLPrime.Eisen.Quartic.Outer
end
end

-- Outer.Far
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Outer
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v Q P M L y a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w H : ℕ}
variable (m₀ : Datum) [NeZero b] (ψ : DirichletCharacter ℂ b)
variable {D : ℝ} {m₀ : Datum}
omit [NeZero b] in
lemma Zone.toll_size (h : Zone Y L Q x) :
    toll Q ⌊L*Q⌋₊ ≤ 2^23 * Q / L := by
  let n := ⌊L*Q⌋₊
  have hn : 0 < n := h.N_pos
  have hl := h.L_pos
  have hq := h.Q_pos
  have ha : L*Q ≤ 2*n := by
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [show L*Q < n+1 from Nat.lt_floor_add_one _]
  have hb : (n:ℝ) ≤ L*Q := Nat.floor_le (by positivity)
  have hd : Q/n ≤ 2/L := (div_le_div_iff₀ (by positivity) hl).mpr (by linarith)
  have he : (2*(n:ℝ))^η ≤ 2*L := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num [η] : η ≤ 1)).trans_eq (Real.rpow_one _))
      ((Real.rpow_le_rpow (by positivity) (hb.trans h.upper) η_pos.le).trans_eq h.length.symm)
      (by positivity) (by norm_num)
  change toll Q n ≤ _
  simp only [toll,Nat.cast_mul,Nat.cast_ofNat]
  rw [show (Q/n)^20 / (n:ℝ) * (2*n:ℝ)^2 = (Q/n)^20 * (4*n) by field_simp; norm_num]
  apply le_trans (b := (2/L)^20 * (4*(L*Q)) * (2*L))
  · gcongr
  field_simp
  nlinarith [show 1 ≤ L^17 from one_le_pow₀ h.l]
def after (N : ℕ) (Q v : ℝ) (c : ℕ) :=
  if N < c then mult (-10) (c/Q) v else 0
omit [NeZero b] in
lemma far_weight (hq : 0 < Q) (hc : 0 < c) (v : ℝ) :
    ‖mult (-10) (c/Q) v‖ = (Q/c)^20 := by
  rw [mult_norm,show (2:ℝ)*(-10) = -(20:ℕ) by norm_num,neg_mul,Real.exp_neg,
    Real.exp_nat_mul,Real.exp_log (by positivity),← inv_pow,inv_div]
omit [NeZero b] in
lemma after_linear (hn : 0 < N) (hq : 0 < Q) (v : ℝ) :
    Trim.Linear (2*N) ((Q/N)^20 / N) (after N Q v) := by
  intro c hc _
  rw [after]
  split
  next h =>
    rw [far_weight hq hc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    gcongr
  rw [norm_zero]
  positivity
omit [NeZero b] in
lemma after_eq (N : ℕ) (Q x t u v : ℝ) :
    ∑ c ∈ Ioc N (2*N), part m₀ ψ c (-10) Q x t u v =
    transfer (-10) t u v * Select.average m₀ ψ (2*N) (after N Q v)
      (x-(-10)) (t-π*v) (u+π*v) := by
  have he : Ioc N (2*N) = (Icc 1 (2*N)).filter (fun c => N < c) := by
    ext; rw [mem_filter,mem_Icc,mem_Ioc]; omega
  rw [he,sum_filter,Select.average,mul_sum]
  apply sum_congr rfl
  intro c _
  rw [part,after]
  split <;> ring
def farCost (D : ℝ) := 2*cost * Real.exp ((-10:ℝ)^2) * D * 2
lemma after_bound (hi : Select.Suitable m₀ b) (hD : 0 < D) (hd : Trim.Clipping m₀ η D)
    (hn : 0 < N) (hq : 0 < Q) (hx : 4 ≤ x) (t u v : ℝ) :
    ‖∑ c ∈ Ioc N (2*N), part m₀ ψ c (-10) Q x t u v‖ ≤
      (farCost D * b * bandwidth t u^9 * toll Q N) * expense 9 v := by
  have hs := hd.total m₀ ψ hi (by positivity : 0 < 2*N) (after_linear hn hq v)
    (by positivity) (by linarith : 0 ≤ x-(-10)) (t-π*v) (u+π*v)
  have ht := (strip_bound le_rfl (by norm_num : (-10:ℝ) ≤ 1)).spec_bound v
  have hτ := tail_nn v
  have hc := cost_pos
  rw [after_eq,norm_mul,transfer_norm]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
    hs (norm_nonneg _) (by positivity)).trans
  apply le_trans (b := 2*cost*tail v*Real.exp ((-10:ℝ)^2) *
    (D * b * (2*load t u v^9) * ((Q/N)^20 / N) * ((2*N:ℕ):ℝ)^2 * ((2*N:ℕ):ℝ)^η))
  · have := Trim.size_pos (t-π*v) (u+π*v)
    gcongr
    exact load_pair t u v
  rw [toll,farCost,expense,load]
  exact le_of_eq (by ring)
end GLPrime.Eisen.Quartic.Outer
end
end

-- Outer.Rest
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Outer
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v Q P M L y a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w H : ℕ}
variable (m₀ : Datum) [NeZero b] (ψ : DirichletCharacter ℂ b)
variable {D : ℝ} {m₀ : Datum}
lemma shell (hi : Select.Suitable m₀ b) (hD : 0 < D) (hd : Trim.Clipping m₀ η D)
    (hn : 0 < N) (hq : 0 < Q) (hx : 4 ≤ x) (t u : ℝ) :
    ‖∑ c ∈ Ioc N (2*N), sector m₀ ψ (Real.exp x/Q) x t u c‖ ≤
    farCost D * b * bandwidth t u^9 * toll Q N * tariff 9 := by
  have ha : (-10:ℝ) ≤ 1 := by norm_num
  have he : ∑ c ∈ Ioc N (2*N), sector m₀ ψ (Real.exp x/Q) x t u c =
      ∫ v : ℝ, ∑ c ∈ Ioc N (2*N), part m₀ ψ c (-10) Q x t u v := by
    rw [integral_finsetSum _ (fun c _ => part_int m₀ ψ le_rfl ha hq c x t u)]
    exact sum_congr rfl fun c hc =>
      (part_integral m₀ ψ le_rfl ha (hn.trans (mem_Ioc.mp hc).1) hq x t u).symm
  rw [he]
  exact integral_bound (after_bound ψ hi hD hd hn hq hx t u)
def full (m₀ : Datum) (Q x t u : ℝ) := combined m₀ ψ (Real.exp x/Q) x t u / Q
lemma Zone.rest_price (h : Zone Y L Q x) (hi : Select.Suitable m₀ b)
    (hD : 0 < D) (hd : Trim.Clipping m₀ η D) (t u : ℝ) :
    ‖full ψ m₀ Q x t u - headSum m₀ ψ L Q x t u/Q‖ ≤
      (2^24 * farCost D * tariff 9) * b * bandwidth t u^9 / L := by
  let F := fun n => farCost D * b * bandwidth t u^9 * toll Q n * tariff 9
  have hτ := tariff_nn 9
  have hΛ := bandwidth_pos t u
  have hc : 0 < farCost D := by have := cost_pos; unfold farCost; positivity
  have hn : ∀ n, 0 < n → 0 ≤ F n := fun n _ => by
    have := toll_nn Q n
    unfold F
    positivity
  have hs : ∀ n, 0 < n → 2*F (2*n) ≤ F n := by
    intro n _
    dsimp [F]
    rw [← mul_assoc 2,← mul_assoc,mul_comm 2 (_ * _ * _),mul_assoc _ 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (toll_double Q n) (by positivity)) hτ
  have hq := h.Q_pos
  have ht := jump (sector_sum m₀ ψ (Real.exp x/Q) x t u) (sector_zero m₀ ψ _ _ _ _)
    h.N_pos F hn hs (fun _ hn => shell ψ hi hD hd hn hq h.x_large t u)
  rw [full,headSum,← sub_div,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hq,div_le_iff₀ hq]
  apply ht.trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.toll_size (by positivity :
      0 ≤ farCost D * b * bandwidth t u^9)) hτ) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
omit [NeZero b] in
theorem aggregate_price (m₀ : Datum) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b),
      Select.Suitable m₀ b → ∀ ⦃Y L Q P x y : ℝ⦄, Zone Y L Q x → Zone Y L P y → ∀ t u : ℝ,
      ‖full ψ m₀ Q x t u - full ψ m₀ P y t u‖ ≤
        A * b^102 * bandwidth t u^102 / L := by
  obtain ⟨A,hA,ha⟩ := head_price m₀
  obtain ⟨D,hD,hd⟩ := Trim.clipping m₀ η_pos (by norm_num [η])
  let G := 2^24 * farCost D * tariff 9
  have hG : 0 ≤ G := by
    have := cost_pos
    have := tariff_nn 9
    unfold G farCost
    positivity
  refine ⟨G+A+G,by positivity,?_⟩
  intro b _ ψ hi Y L Q P x y h h' t u
  have hL := h.L_pos
  have hΛ := band_one t u
  have hb : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hv : G * b * bandwidth t u^9 / L ≤ G * b^102 * bandwidth t u^102 / L := by
    have := bandwidth_pos t u
    gcongr
    · exact le_self_pow₀ hb (by decide)
    · norm_num
  have h₁ := (h.rest_price ψ hi hD hd t u).trans hv
  have h₂ := ha ψ hi h h' t u
  have h₃ := (h'.rest_price ψ hi hD hd t u).trans hv
  rw [norm_sub_rev] at h₃
  apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
  apply (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₂ h₃))).trans_eq
  ring
end GLPrime.Eisen.Quartic.Outer
end
end

-- Outer.Original
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Outer
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v Q P M L y a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w H : ℕ}
variable (m₀ : Datum) [NeZero b] (ψ : DirichletCharacter ℂ b)
variable {D : ℝ} {m₀ : Datum}
omit [NeZero b] in
lemma pair_band (t u : ℝ) : pairHeight t u ≤ 16*bandwidth t u^3 := by
  have hl : height t ≤ bandwidth t u := by
    unfold height bandwidth; linarith [abs_nonneg u,Real.pi_pos]
  have hr : height u ≤ bandwidth t u := by
    unfold height bandwidth; linarith [abs_nonneg t,Real.pi_pos]
  have ht := height_pos t
  have hu := height_pos u
  rw [pairHeight]
  apply le_trans (b := (2*bandwidth t u)^3+(2*bandwidth t u)^3)
  · gcongr
  exact le_of_eq (by ring)
omit [NeZero b] in
lemma Zone.sq_length (h : Zone Y L Q x) :
    (Real.exp x)^(η/8) * (Real.exp x/Q)^(2*(η/8)) ≤ Real.sqrt L := by
  have he := (Real.rpow_le_rpow (Real.exp_pos _).le h.X_high
    (by norm_num [η] : 0 ≤ η/8))
  have hr := Real.rpow_le_rpow (zero_le_one.trans h.R_low) (h.R_bound.trans h.q_bound)
    (by norm_num [η] : 0 ≤ 2*(η/8))
  apply (mul_le_mul he hr (by have := h.Q_pos; positivity) (by positivity)).trans_eq
  rw [← Real.rpow_natCast_mul h.Y_pos.le,← Real.rpow_add h.Y_pos,Real.sqrt_eq_rpow,
    h.length,← Real.rpow_mul h.Y_pos.le]
  push_cast
  congr 1
  ring
lemma Zone.cost_first (h : Zone Y L Q x) (t u : ℝ) :
    scaleError (η/8) ((b:ℝ)^2*(Real.exp x/Q)) x t u ≤
      16 * b^4 * bandwidth t u^3 * Q / Real.sqrt L := by
  have hb : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hb' := zero_lt_one.trans_le hb
  have hq := h.Q_pos
  have hl := h.L_pos
  let R := Real.exp x / Q
  have hr : 0 < R := by unfold R; positivity
  have hB : ((b:ℝ)^2)^(2*(η/8)) ≤ (b:ℝ)^2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb) ?_).trans_eq (Real.rpow_one _)
    norm_num [η]
  have hw := pairHeight_pos t u
  have hm : Real.exp (η/8*x) = (Real.exp x)^(η/8) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm]
  rw [scaleError,hm,Real.rpow_add (by positivity),Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity)]
  apply le_trans (b := ((Real.exp x)^(η/8) * R^(2*(η/8))) *
    ((b:ℝ)^2 * ((b:ℝ)^2)^(2*(η/8))) * pairHeight t u * R)
  · exact le_of_eq (by dsimp [R]; ring)
  apply le_trans (b := Real.sqrt L * ((b:ℝ)^2*(b:ℝ)^2) * (16*bandwidth t u^3) * R)
  · gcongr
    · exact h.sq_length
    · exact pair_band t u
  rw [le_div_iff₀ (by positivity),show Real.sqrt L * ((b:ℝ)^2*(b:ℝ)^2) *
      (16*bandwidth t u^3) * R * Real.sqrt L =
    16*b^4*bandwidth t u^3*(R*L) by
      linear_combination 16*(b:ℝ)^4*bandwidth t u^3*R * Real.sq_sqrt hl.le]
  exact mul_le_mul_of_nonneg_left h.R_high (by have := bandwidth_pos t u; positivity)
lemma mod_extend (hk : k ∈ b.divisors) : (Select.base ψ).Mod (b^2/k) := by
  have he := Select.retain (dvd_refl (b^2)) (Nat.dvd_of_mem_divisors hk)
  intro n
  rw [Select.base_mod ψ n,Select.base_mod ψ (n % (b^2/k)),Nat.mod_mod_of_dvd n he]
def density (b : ℕ) := (b.totient:ℝ)/(b:ℝ)^3 * Band.area
lemma density_pos : 0 < density b := by
  have hb := NeZero.pos b
  have ht := Nat.totient_pos.mpr hb
  have ha := area_pos
  unfold density
  positivity
lemma density_large : area ≤ density b * b^3 := by
  have hb := NeZero.pos b
  have ht : (1:ℝ) ≤ b.totient := by exact_mod_cast Nat.totient_pos.mpr hb
  rw [density,show (b.totient:ℝ) / b^3 * area * b^3 = b.totient * area by field_simp]
  exact le_mul_of_one_le_left area_pos.le ht
def mean (m₀ : Datum) (x t u : ℝ) :=
  Band.moment m₀ (Select.base ψ) x t u / (Real.exp x:ℂ)
end GLPrime.Eisen.Quartic.Outer
end
end

-- Outer.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Outer
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open DirichletCharacter Band
variable {R T Y X B C x t u v Q P M L y a ε δ : ℝ} {f g : ℕ → ℂ}
variable {b c d i l j r s q e h w H : ℕ}
variable (m₀ : Datum) [NeZero b] (ψ : DirichletCharacter ℂ b)
variable {D : ℝ} {m₀ : Datum}
omit [NeZero b] in
lemma divisor_card (b : ℕ) : (b.divisors.card:ℝ) ≤ b := by
  have hc : b.divisors ⊆ Icc 1 b := fun n hn => mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hn,Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hn).2)
      (Nat.dvd_of_mem_divisors hn)⟩
  simpa [Nat.card_Icc] using (Nat.cast_le (α:=ℝ)).mpr (card_le_card hc)
lemma full_sub (hq : 0 < Q) (x t u : ℝ) :
    full ψ m₀ Q x t u - (density b:ℂ) * mean ψ m₀ x t u =
      (∑ k ∈ b.divisors, Select.mu k / (k:ℂ) *
        (Band.aggregate m₀ (Select.base ψ) (b^2/k) ((b:ℝ)^2*(Real.exp x/Q)) x t u -
          ((area/((b:ℝ)^2*(Real.exp x/Q)):ℝ):ℂ) * moment m₀ (Select.base ψ) x t u)) / Q := by
  simp only [full,combined,mean,mul_sub,sum_sub_distrib,← sum_mul,Select.sum_mobius,
    density,sub_div]
  congr 1
  have hb := NeZero.pos b
  push_cast
  field_simp [show (Q:ℂ) ≠ 0 by exact_mod_cast hq.ne']
omit [NeZero b] in
theorem first_price (m₀ : Datum) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b)
      ⦃Y L Q x : ℝ⦄, Zone Y L Q x → ∀ t u : ℝ,
      ‖full ψ m₀ Q x t u - (density b:ℂ)*mean ψ m₀ x t u‖ ≤
      A * b^5 * bandwidth t u^3 / Real.sqrt L := by
  obtain ⟨C,hC,hc⟩ := original_side m₀ (by norm_num [η] : 0 < η/8) (by norm_num [η])
  refine ⟨16*C,by positivity,?_⟩
  intro b _ ψ Y L Q x h t u
  have hb := NeZero.pos b
  have hq := h.Q_pos
  have hΛ := bandwidth_pos t u
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hr := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hb' (n:=2)) h.R_low
  rw [full_sub ψ hq,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hq,div_le_iff₀ hq]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _k ∈ b.divisors,
      C * (16 * (b:ℝ)^4 * bandwidth t u^3 * Q / Real.sqrt L))
  · apply sum_le_sum
    intro k hk
    have hk' := Nat.pos_of_mem_divisors hk
    have hp : 0 < b^2/k := Nat.div_pos (Nat.le_of_dvd (by positivity)
      (Select.drop (dvd_refl _) (Nat.dvd_of_mem_divisors hk))) hk'
    have hm : ‖Select.mu k / (k:ℂ)‖ ≤ 1 := by
      rw [norm_div,norm_natCast]
      exact (div_le_self (norm_nonneg _) (by exact_mod_cast hk')).trans (Select.mu_small _)
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hm).trans
    exact (hc _ _ _ _ _ _ hp (mod_extend ψ hk) hr h.x_large).trans
      (mul_le_mul_of_nonneg_left (h.cost_first (b:=b) _ _) hC.le)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (divisor_card b) (by positivity)).trans_eq (by ring)
omit [NeZero b] in
theorem square_compare (m₀ : Datum) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b),
      Select.Suitable m₀ b → ∀ ⦃Y L Q P x y : ℝ⦄, Zone Y L Q x → Zone Y L P y → ∀ t u : ℝ,
      ‖mean ψ m₀ x t u - mean ψ m₀ y t u‖ ≤
        A * b^105 * bandwidth t u^102 / Real.sqrt L := by
  obtain ⟨A,hA,ha⟩ := first_price m₀
  obtain ⟨B,hB,hb⟩ := aggregate_price m₀
  have hw := area_pos
  refine ⟨(A+B+A)/area,by positivity,?_⟩
  intro b _ ψ hi Y L Q P x y h h' t u
  have hl := h.L_pos
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast NeZero.pos b
  have hΛ := band_one t u
  have hΛ' := bandwidth_pos t u
  have h₂ : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_iff]
    exact ⟨hl.le,le_self_pow₀ h.l (by decide)⟩
  have hv : A * b^5 * bandwidth t u^3 / Real.sqrt L ≤
      A * b^102 * bandwidth t u^102 / Real.sqrt L := by gcongr <;> norm_num
  have h₁ := (ha ψ h t u).trans hv
  have h₃ := (ha ψ h' t u).trans hv
  rw [norm_sub_rev] at h₁
  have h₄ := (hb ψ hi h h' t u).trans (div_le_div_of_nonneg_left
    (by positivity) (by positivity) h₂)
  have he : ‖(density b:ℂ)*mean ψ m₀ x t u - density b * mean ψ m₀ y t u‖ ≤
      (A+B+A)*b^102*bandwidth t u^102 / Real.sqrt L := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    apply (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add h₄ h₃))).trans_eq
    ring
  rw [← mul_sub,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos density_pos] at he
  apply le_of_mul_le_mul_left _ hw
  apply (mul_le_mul_of_nonneg_right (density_large (b:=b)) (norm_nonneg _)).trans
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he (show 0 ≤ (b:ℝ)^3 by positivity)).trans_eq
    (by field_simp)
end GLPrime.Eisen.Quartic.Outer
end
end

-- Outer.Limit
section
namespace GLPrime.Eisen.Quartic.Outer
open Complex Band
noncomputable section
def start : ℝ := 2/η
def rate : ℝ := η/4
theorem start_pos : 0 < start := div_pos (by norm_num) η_pos
theorem rate_pos : 0 < rate := div_pos η_pos (by norm_num)
variable {r z x y : ℝ}
theorem zone_exp (hr : 1 ≤ r*η) (hz : (2-6*η)*r ≤ z) (hz' : z ≤ (2-3*η)*r) :
    Zone (Real.exp r) (Real.exp (r*η)) (Real.exp ((z+r)/3)) z := by
  have hr' : 0 < r := pos_of_mul_pos_left (zero_lt_one.trans_le hr) η_pos.le
  have hs : 0 ≤ (z+r)/3 := by
    have hb : 0 ≤ (2-6*η)*r := mul_nonneg (by norm_num [η]) hr'.le
    linarith
  refine ⟨Real.one_le_exp hr'.le,?_,?_,Real.one_le_exp hs,?_,?_,?_⟩
  · linarith only [hr,Real.add_one_le_exp (r*η)]
  · rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  · rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith only [hz]
  · rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hz']
  rw [← Real.exp_nat_mul,← Real.exp_sub]
  push_cast
  congr 1
  ring
theorem nearby (m₀ : Datum) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b),
      Select.Suitable m₀ b → ∀ x y : ℝ, start ≤ x → x ≤ y → y ≤ x+1 → ∀ t u : ℝ,
      ‖mean ψ m₀ x t u - mean ψ m₀ y t u‖ ≤ A * b^105 * bandwidth t u^102 * Real.exp (-rate*x) := by
  obtain ⟨A,ha,hA⟩ := square_compare m₀
  refine ⟨A,ha,?_⟩
  intro b _ ψ hi x y hx hy hy' t u
  let r := x / (2-6*η)
  have hp : 0 < 2-6*η := by norm_num [η]
  have he : (2-6*η)*r = x := mul_div_cancel₀ x hp.ne'
  have hr : 0 < r := div_pos (start_pos.trans_le hx) hp
  have h₂ : x ≤ 2*r := by linarith [mul_pos η_pos hr]
  have hs : 1 ≤ r*η := by
    have h₁ := (div_le_iff₀ η_pos).mp hx
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ η_pos.le]
  have hz : x+1 ≤ (2-3*η)*r := by linarith only [he,hs]
  have hu := zone_exp hs he.le ((le_add_of_nonneg_right zero_le_one).trans hz)
  have hv := zone_exp hs (he.le.trans hy) (hy'.trans hz)
  apply (hA ψ hi hu hv t u).trans
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,
    div_eq_mul_inv,← Real.exp_neg]
  have := bandwidth_pos t u
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,rate]
  linarith only [mul_le_mul_of_nonneg_right h₂ η_pos.le]
end
end GLPrime.Eisen.Quartic.Outer
namespace GLPrime.Eisen.Quartic.Outer
open Complex Band Filter
open scoped Topology
noncomputable section
def denom := 1 - Real.exp (-rate)
def loss := (1 + 1/denom) * Real.exp rate
theorem ratio_lt : Real.exp (-rate) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr rate_pos)
theorem denom_pos : 0 < denom := sub_pos.mpr ratio_lt
theorem loss_pos : 0 < loss := by have := denom_pos; unfold loss; positivity
theorem limit_estimate {f : ℝ → ℂ} {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ x y, start ≤ x → x ≤ y → y ≤ x+1 → ‖f x - f y‖ ≤ A*Real.exp (-rate*x)) :
    ∃ z : ℂ, ∀ x : ℝ, start ≤ x → ‖f x - z‖ ≤ loss*A*Real.exp (-rate*x) := by
  let g := fun n : ℕ => f (start+n)
  have hg (n : ℕ) : dist (g n) (g (n+1)) ≤ A*Real.exp (-rate*start)*Real.exp (-rate)^n := by
    unfold g
    rw [dist_eq_norm,Nat.cast_add,Nat.cast_one,← add_assoc,← Real.exp_nat_mul,mul_assoc,← Real.exp_add,
      show -rate*start+↑n*(-rate) = -rate*(start+n) by ring]
    exact h _ _ (by simp) (by linarith) le_rfl
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ ratio_lt hg)
  refine ⟨z,fun x hx => ?_⟩
  let n := ⌊x-start⌋₊
  have hn : start + n ≤ x := by
    change start + (⌊x-start⌋₊:ℝ) ≤ x
    linarith only [Nat.floor_le (sub_nonneg.mpr hx)]
  have hn' : x ≤ start+n+1 := by
    change x ≤ start + (⌊x-start⌋₊:ℝ)+1
    linarith only [Nat.lt_floor_add_one (x-start)]
  have hu := dist_le_of_le_geometric_of_tendsto _ _ ratio_lt hg hz n
  rw [dist_eq_norm,← Real.exp_nat_mul,mul_assoc,← Real.exp_add,
    show -rate*start+↑n*(-rate) = -rate*(start+n) by ring] at hu
  have hv := h _ _ (by simp) hn hn'
  rw [norm_sub_rev] at hv
  have he : Real.exp (-rate*(start+n)) ≤ Real.exp rate * Real.exp (-rate*x) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hn' rate_pos.le]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (g n) _).trans
  apply (add_le_add hv hu).trans
  have ht := mul_le_mul_of_nonneg_left he ha
  apply (add_le_add ht (div_le_div_of_nonneg_right ht denom_pos.le)).trans_eq
  unfold loss denom
  ring
theorem moment_limit (m₀ : Datum) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {b : ℕ} [NeZero b] (ψ : DirichletCharacter ℂ b),
      Select.Suitable m₀ b → ∀ t u : ℝ, ∃ z : ℂ, ∀ x : ℝ, start ≤ x →
      ‖mean ψ m₀ x t u - z‖ ≤ A * b^105 * bandwidth t u^102 * Real.exp (-rate*x) := by
  obtain ⟨A,ha,h⟩ := nearby m₀
  refine ⟨loss*A,mul_nonneg loss_pos.le ha,@fun b _ ψ hi t u => ?_⟩
  have hb := bandwidth_pos t u
  rw [mul_assoc loss,mul_assoc loss]
  exact limit_estimate (by positivity) (fun x y hx hy hy' => h ψ hi x y hx hy hy' t u)
end
end GLPrime.Eisen.Quartic.Outer
end

-- Square.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Square
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed Band
open GLPrime.Line.Series (Euler)
variable {R T Y X B C x t u v H M L y a ε δ : ℝ}
variable {b c d i l j r e h : ℕ}
variable (m₀ : Datum) (ψ : DirichletCharacter ℂ b)
def pureTerm (s : ℂ) (n : ℕ) := (↑(‖coeff m₀ n‖^2):ℂ) * cexp (-s * Real.log n)
theorem pureTerm_zero (s : ℂ) : pureTerm m₀ s 0 = 0 := by simp [pureTerm]
theorem pureTerm_norm (s : ℂ) {n : ℕ} (hn : 0 < n) :
    ‖pureTerm m₀ s n‖ = ‖coeff m₀ n‖^2 * (n:ℝ)^(-s.re) := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [pureTerm,norm_mul,Complex.norm_of_nonneg (sq_nonneg _),norm_exp,mul_re,
    ofReal_re,ofReal_im,mul_zero,sub_zero,neg_re,Real.rpow_def_of_pos hp,mul_comm (-s.re)]
theorem pureTerm_sum {s : ℂ} (hs : 1 < s.re) : Summable (pureTerm m₀ s) := by
  let ε := (s.re-1)/8
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨C,hc,ht⟩ := div_price he
  have hc' : 0 < C := by linarith
  apply Summable.of_norm_bounded ((Band.decay_sum (show 0 < 4*ε by positivity)).mul_left (C^4))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [pureTerm_zero,norm_zero]; exact mul_nonneg (by positivity) (decay_nn _ _)
  have hp : 0 < (n:ℝ) := by positivity
  rw [pureTerm_norm m₀ s hn]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ((coeff_bound m₀ n).trans
      (pow_le_pow_left₀ (tauD_nn _) (ht n) 2)) 2) (by positivity)).trans_eq
  rw [← pow_mul,show 2*2=4 by rfl,mul_pow,mul_assoc,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_add hp,Band.decay]
  push_cast
  rw [show ε*4 + -s.re = -1-4*ε by unfold ε; ring]
def coeffs (n : ℕ) : ℂ := ψ n * (‖coeff m₀ n‖^2:ℝ)
def zterm (s : ℂ) (n : ℕ) := ψ n * pureTerm m₀ s n
def series (s : ℂ) := LSeries (coeffs m₀ ψ) s
lemma zterm_eq (s : ℂ) : zterm m₀ ψ s = LSeries.term (coeffs m₀ ψ) s := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [zterm,pureTerm_zero]
  rw [zterm,pureTerm,LSeries.term_of_ne_zero hn.ne',coeffs,div_eq_mul_inv,
    ← cpow_neg]
  rw [cpow_def_of_ne_zero (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  simp only [← ofReal_natCast,ofReal_log (Nat.cast_nonneg n),mul_assoc,mul_comm (-s)]
theorem zterm_sum (hs : 1 < s.re) : Summable (zterm m₀ ψ s) := by
  apply Summable.of_norm_bounded (pureTerm_sum m₀ hs).norm
  intro n
  rw [zterm,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)
theorem series_sum (hs : 1 < s.re) : HasSum (zterm m₀ ψ s) (series m₀ ψ s) := by
  have h := zterm_sum m₀ ψ hs
  rw [zterm_eq] at h ⊢
  exact h.hasSum
end GLPrime.Eisen.Quartic.Square
end
end

end Ogp01AnglesFixedProof
end SignedDelta
