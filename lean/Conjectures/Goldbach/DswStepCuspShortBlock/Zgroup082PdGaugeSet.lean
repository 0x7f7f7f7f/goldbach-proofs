import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup081PdForms

section zPdGaugeSet

/-! Simultaneous sup norms on series with prescribed support. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type}

abbrev Weights (J Ω : Type) := J → Ω → PosReal
variable {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}

def deck (w : Weights J Ω) (s : Set Ω) : Submodule K (Ω → K) := {
  carrier := {f | (∀ i ∉ s, f i = 0) ∧
    (∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖f i‖ * (w j i).val ≤ C)}
  zero_mem' := ⟨by simp,fun _ => ⟨0,le_rfl,by simp⟩⟩
  , add_mem' {f g} hf hg := by
    refine ⟨fun i hi => by rw [Pi.add_apply,hf.1 i hi,hg.1 i hi,add_zero],fun j => ?_⟩
    obtain ⟨A,hA,ha⟩ := hf.2 j
    obtain ⟨B,hB,hb⟩ := hg.2 j
    exact ⟨A+B,add_nonneg hA hB,fun i =>
      (mul_le_mul_of_nonneg_right (norm_add_le _ _) (w j i).2.le).trans
        ((add_mul _ _ _).le.trans (add_le_add (ha i) (hb i)))⟩
  smul_mem' c f hf := by
    refine ⟨fun i hi => by rw [Pi.smul_apply,hf.1 i hi,smul_zero],fun j => ?_⟩
    obtain ⟨A,hA,ha⟩ := hf.2 j
    refine ⟨‖c‖*A,by positivity,fun i => ?_⟩
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha i) (norm_nonneg _)
}

abbrev Rows (w : Weights J Ω) (s : Set Ω) := ↥(deck w s)

def size (j : J) (f : Rows w s) : ℝ := ⨆ i, ‖f.val i‖ * (w j i).1

lemma digit_le (j : J) (f : Rows w s) (i : Ω) : ‖f.val i‖ * (w j i).1 ≤ size j f := by
  obtain ⟨C,_,hc⟩ := f.property.2 j
  exact le_ciSup (show BddAbove (Set.range fun i => ‖f.val i‖ * (w j i).1) from ⟨C,by rintro _ ⟨n,rfl⟩; exact hc n⟩) i

lemma size_le {f : Rows w s} (hb : 0 ≤ B) (h : ∀ i, ‖f.val i‖ * (w j i).1 ≤ B) :
    size j f ≤ B := by
  cases isEmpty_or_nonempty Ω with
  | inl he => simpa [size,ciSup_of_empty] using hb
  | inr he => exact ciSup_le h

lemma size_nonneg (j : J) (f : Rows w s) : 0 ≤ size j f := by
  cases isEmpty_or_nonempty Ω with
  | inl he => simp [size]
  | inr he =>
    obtain ⟨i⟩ := he
    exact (mul_nonneg (norm_nonneg _) (w j i).2.le).trans (digit_le j f i)

lemma size_zero (j : J) : size j (0:Rows w s) = 0 :=
  le_antisymm (size_le le_rfl fun i => by simp) (size_nonneg ..)

lemma eq_zero {f : Rows w s} (h : size j f ≤ 0) : f=0 := by
  refine Subtype.ext (funext fun i => norm_le_zero_iff.mp ?_)
  exact nonpos_of_mul_nonpos_left ((digit_le j f i).trans h) (w j i).2

lemma size_add (j : J) (f g : Rows w s) :
    size j (f+g) ≤ max (size j f) (size j g) := by
  apply size_le ((size_nonneg j f).trans (le_max_left ..))
  intro i
  exact (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (w j i).2.le).trans
    ((max_mul_of_nonneg _ _ (w j i).2.le).le.trans
      (max_le_max (digit_le j f i) (digit_le j g i)))

end DSWBlock.Phase.Dense

end

end zPdGaugeSet

section zPdGaugeSum

/-! Pointwise geometry of weighted rows. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}

lemma size_neg (j : J) (f : Rows w s) : size j (-f) = size j f := by
  simp [size]

lemma size_sub (j : J) (f g : Rows w s) :
    size j (f-g) ≤ max (size j f) (size j g) := by
  simpa only [sub_eq_add_neg,size_neg] using size_add j f (-g)

lemma size_smul (j : J) (a : K) (f : Rows w s) :
    size j (a • f) ≤ ‖a‖ * size j f := by
  refine size_le (mul_nonneg (norm_nonneg _) (size_nonneg j f)) fun i => ?_
  rw [Submodule.coe_smul_of_tower,Pi.smul_apply,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (digit_le j f i) (norm_nonneg _)

lemma size_sum {α : Type} (S : Finset α) {a : α → Rows w s}
    (hb : 0≤B) (ha : ∀ i ∈ S, size j (a i) ≤ B) :
    size j (∑ i ∈ S, a i) ≤ B := by
  induction S using Finset.induction_on with
  | empty => rwa [sum_empty,size_zero]
  | @insert b S h ih =>
    rw [sum_insert h]
    exact (size_add ..).trans (max_le (ha b (mem_insert_self ..)) (ih
      fun i hi => ha i (mem_insert_of_mem hi)))

def sumRow (a : ℕ → Rows w s) (C : J → ℝ) (hc : ∀ j, 0 ≤ C j)
    (ha : ∀ j n, size j (a n) ≤ C j) : Rows w s :=
  ⟨fun i => ∑' n, (a n).val i, by
    refine ⟨fun i hi => (tsum_congr (fun n => (a n).property.1 i hi)).trans tsum_zero, fun j => ⟨C j,hc j,fun i => ?_⟩⟩
    exact (le_div_iff₀ (w j i).2).mp <|
      IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
        (div_nonneg (hc j) (w j i).2.le) fun n =>
        (le_div_iff₀ (w j i).2).mpr ((digit_le j _ i).trans (ha j n))⟩

lemma sumRow_le (a : ℕ → Rows w s) (C : J → ℝ) (hc : ∀ j, 0 ≤ C j)
    (ha : ∀ j n, size j (a n) ≤ C j) (j : J) : size j (sumRow a C hc ha) ≤ C j := by
  refine size_le (hc j) fun i => ?_
  exact (le_div_iff₀ (w j i).2).mp <|
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg (hc j) (w j i).2.le)
      fun n => (le_div_iff₀ (w j i).2).mpr ((digit_le j _ i).trans (ha j n))

end DSWBlock.Phase.Dense

end

end zPdGaugeSum

section zPdIterate

/-! Geometric series for simultaneous nonarchimedean bounds. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}

structure Contracts (T : Module.End K (Rows w s)) where
  c : J → ℝ
  lo : ∀ j, 0 ≤ c j
  hi : ∀ j, c j < 1
  act : ∀ j f, size j (T f) ≤ c j * size j f

namespace Contracts
variable {T : Module.End K (Rows w s)} (H : Contracts T) (f : Rows w s)

lemma power (j : J) (n : ℕ) : size j ((T^n) f) ≤ H.c j ^ n * size j f := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul]; exact le_rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc]
    exact (H.act j _).trans (mul_le_mul_of_nonneg_left ih (H.lo j))

include H in
lemma plain (j : J) (n : ℕ) : size j ((T^n) f) ≤ size j f :=
  (H.power f j n).trans (mul_le_of_le_one_left (size_nonneg j _)
    (pow_le_one₀ (H.lo j) (H.hi j).le))

def series := sumRow (fun n => (T^n) f) (fun j => size j f) (fun j => size_nonneg j f) (H.plain f)

lemma series_le (j : J) : size j (H.series f) ≤ size j f := sumRow_le .. 

include H in
lemma summable [Nonempty J] (i : Ω) : Summable fun n : ℕ => ((T^n) f).val i := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have hs := ((summable_geometric_of_lt_one (H.lo j) (H.hi j)).mul_right
    (size j f)).div_const (w j i).val
  exact Summable.of_norm_bounded hs (fun n => (le_div_iff₀ (w j i).2).mpr
    ((digit_le ..).trans (H.power f j n)))

lemma remainder [Nonempty J] (j : J) (n : ℕ) :
    size j (H.series f - ∑ k ∈ range n, (T^k) f) ≤ H.c j ^ n * size j f := by
  have hb := mul_nonneg (pow_nonneg (H.lo j) n) (size_nonneg j f)
  refine size_le hb fun i => ?_
  have he : (H.series f - ∑ k ∈ range n, (T^k) f).val i =
      ∑' m : ℕ, ((T^(m+n)) f).val i := by
    have h := (H.summable f i).sum_add_tsum_nat_add n
    rw [Submodule.coe_sub, Pi.sub_apply,Submodule.coe_sum,Finset.sum_apply]
    exact sub_eq_iff_eq_add'.mpr h.symm
  rw [he]
  apply (le_div_iff₀ (w j i).2).mp
  apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hb (w j i).2.le)
  intro m
  apply (le_div_iff₀ (w j i).2).mpr
  exact ((digit_le ..).trans (H.power f j (m+n))).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (H.lo j) (H.hi j).le (Nat.le_add_left ..)) (size_nonneg j f))

end Contracts

end DSWBlock.Phase.Dense

end

end zPdIterate

section zPdNeumann

/-! Simultaneous bounded right inverse of the identity minus a contraction. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}

namespace Contracts
variable {T : Module.End K (Rows w s)} (H : Contracts T) (f : Rows w s)
  [Nonempty J]

include H in
lemma unique {x : Rows w s} (h : x - T x = 0) : x=0 := by
  obtain ⟨j⟩ := ‹Nonempty J›
  apply eq_zero (j:=j)
  by_contra! hp
  exact (mul_lt_of_lt_one_left hp (H.hi j)).not_ge
    ((congrArg (size j) (sub_eq_zero.mp h)).le.trans (H.act j x))

omit [Nonempty J] in
lemma sequence (T : Module.End K (Rows w s)) (n : ℕ) :
    ∑ i ∈ range (n+1), (T^i) f = f + T (∑ i ∈ range n, (T^i) f) := by
  rw [sum_range_succ',map_sum,pow_zero,add_comm]
  refine congrArg (f + ·) (sum_congr rfl fun i _ => ?_)
  rw [pow_succ']
  rfl

lemma fixed : H.series f - T (H.series f) = f := by
  obtain ⟨j⟩ := ‹Nonempty J›
  apply sub_eq_zero.mp
  apply eq_zero (j:=j)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (H.lo j) (H.hi j)).mul_const (size j f)
  rw [zero_mul] at hl
  refine ge_of_tendsto hl (Eventually.of_forall fun n => ?_)
  let a t := ∑ i ∈ range t, (T^i) f
  have he : H.series f - T (H.series f) - f =
      (H.series f - a (n+1)) - T (H.series f - a n) := by
    simp only [a,sequence f T n,map_sub]
    abel
  rw [he]
  have hm : H.c j^(n+1) * size j f ≤ H.c j^n * size j f :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (H.lo j) (H.hi j).le (by omega))
      (size_nonneg j f)
  refine (size_sub ..).trans (max_le ((H.remainder f j _).trans hm) ?_)
  refine (H.act ..).trans ((mul_le_mul_of_nonneg_left (H.remainder f j n) (H.lo j)).trans ?_)
  rwa [← mul_assoc,← pow_succ']

def solve : Module.End K (Rows w s) where
  toFun := H.series
  map_add' f g := by
    apply sub_eq_zero.mp
    apply H.unique
    rw [map_sub,map_add]
    rw [show ∀ x y z w : Rows w s, x - y - (z - w) = (x-z)-(y-w) from
      fun _ _ _ _ => by abel, H.fixed, add_sub_add_comm, H.fixed,H.fixed,sub_self]
  map_smul' c f := by
    apply sub_eq_zero.mp
    apply H.unique
    rw [map_sub,map_smul,RingHom.id_apply]
    rw [show ∀ x y z w : Rows w s, x - y - (z - w) = (x-z)-(y-w) from
      fun _ _ _ _ => by abel, H.fixed,← smul_sub,H.fixed,sub_self]

lemma solve_spec (f : Rows w s) : H.solve f - T (H.solve f) = f := H.fixed f
lemma solve_le (j : J) (f : Rows w s) : size j (H.solve f) ≤ size j f := H.series_le f j

end Contracts

end DSWBlock.Phase.Dense

end

end zPdNeumann

section zPdDivisor

/-! Elimination on the support of several radius conditions. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
variable {a b : Set Ω} {D M L : Module.End K (Rows w s)}

def embed (w : Weights J Ω) (h : a ⊆ b) : Rows w a →ₗ[K] Rows w b where
  toFun f := ⟨f.val,fun i hi => f.property.1 i (mt (@h i) hi),f.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma embed_injective (w : Weights J Ω) (h : a ⊆ b) :
    Function.Injective (embed w h) := fun _ _ e => Subtype.ext (congrArg (fun x : Rows w b => x.val) e)

lemma size_embed (h : a ⊆ b) (j : J) (x : Rows w a) :
    size j (embed w h x) = size j x := rfl

def Supported (s : Set Ω) {a : Set Ω} (x : Rows w a) : Prop := ∀ i ∉ s, x.val i=0

lemma supported_embed (w : Weights J Ω) (h : a ⊆ b) (x : Rows w a) :
    Supported a (embed w h x) := x.property.1

/-- Removing the leading term lowers the norm by at most the reciprocal of its weight. -/
structure Pivot (w : Weights J Ω) (s a : Set Ω) where
  up : Module.End K (Rows w s)
  down : Module.End K (Rows w s)
  μ : J → PosReal
  inv : ∀ x, down (up x) = x
  drop : ∀ x, down x = 0 ↔ Supported a x
  rise : ∀ j x, size j (up x) ≤ (μ j).val * size j x
  fall : ∀ j x, (μ j).val * size j (down x) ≤ size j x

structure Leading (F : Pivot w s a) (D : Module.End K (Rows w s)) where
  c : J → ℝ
  lo : ∀ j, 0 ≤ c j
  hi : ∀ j, c j < 1
  err : ∀ j x, size j (F.up x - D x) ≤ (F.μ j).val * (c j * size j x)

namespace Leading
variable {F : Pivot w s a} (H : Leading F D)
include H

lemma bound (j : J) (x : Rows w s) : size j (D x) ≤ (F.μ j).val * size j x := by
  have he : D x = F.up x - (F.up x - D x) := by abel
  rw [he]
  exact (size_sub ..).trans (max_le (F.rise ..) ((H.err ..).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (size_nonneg ..) (H.hi j).le)
      (F.μ j).2.le)))

def contract : Contracts (1 - F.down.comp D) where
  c := H.c
  lo := H.lo
  hi := H.hi
  act j x := by
    apply le_of_mul_le_mul_left _ (F.μ j).2
    change (F.μ j).1 * size j (x - F.down (D x)) ≤ _
    have he : x - F.down (D x) = F.down (F.up x - D x) := by rw [map_sub,F.inv]
    rw [he]
    exact (F.fall ..).trans (H.err ..)

end Leading

end DSWBlock.Phase.Dense

end

end zPdDivisor

section zPdDivide

/-! Exact division and the remainder projection. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
variable {a b : Set Ω} {D M L : Module.End K (Rows w s)}
namespace Leading
variable [Nonempty J] {F : Pivot w s a} (H : Leading F D)

def quotient := H.contract.solve.comp F.down
def remainder : Module.End K (Rows w s) := 1 - D.comp H.quotient

lemma quotient_down (x : Rows w s) : F.down (D (H.quotient x)) = F.down x := by
  have hi := H.contract.solve_spec (F.down x)
  change H.quotient x - (H.quotient x - F.down (D (H.quotient x))) = F.down x at hi
  rwa [sub_sub_cancel] at hi

include H in
lemma unique {x : Rows w s} (h : F.down (D x)=0) : x=0 := by
  apply H.contract.unique
  change x-(x-F.down (D x)) = 0
  rw [sub_sub_cancel,h]

include H in
lemma injective : Function.Injective D := by
  intro x y h
  exact sub_eq_zero.mp (H.unique (by rw [map_sub,h,sub_self,map_zero]))

lemma rem_eq (x : Rows w s) : H.remainder x = x - D (H.quotient x) := rfl

lemma support (x : Rows w s) : Supported a (H.remainder x) := by
  apply (F.drop _).mp
  rw [H.rem_eq,map_sub,H.quotient_down,sub_self]

lemma keep (x : Rows w s) (hx : Supported a x) : H.remainder x=x := by
  rw [H.rem_eq,quotient,LinearMap.comp_apply,(F.drop _).mpr hx,map_zero,map_zero,sub_zero]

lemma kill (x : Rows w s) : H.remainder (D x) = 0 := by
  have he : H.quotient (D x) - x = 0 := H.unique <| by
    rw [map_sub,map_sub,H.quotient_down,sub_self]
  rw [H.rem_eq,sub_eq_zero.mp he,sub_self]

lemma rem_size (j : J) (x : Rows w s) : size j (H.remainder x) ≤ size j x := by
  rw [H.rem_eq]
  refine (size_sub ..).trans (max_le le_rfl ((H.bound ..).trans ?_))
  exact (mul_le_mul_of_nonneg_left (H.contract.solve_le ..) (F.μ j).2.le).trans (F.fall ..)

def project : Rows w s →ₗ[K] Rows w (s ∩ a) where
  toFun x := ⟨(H.remainder x).val, fun i hi => by
    by_cases h : i ∈ s
    · exact H.support x i (fun ha => hi ⟨h,ha⟩)
    exact (H.remainder x).property.1 i h, (H.remainder x).property.2⟩
  map_add' x y := Subtype.ext (congrArg (fun y : Rows w s => y.val) (map_add H.remainder x y))
  map_smul' c x := Subtype.ext (congrArg (fun y : Rows w s => y.val) (map_smul H.remainder c x))

lemma project_embed (x : Rows w s) :
    embed w Set.inter_subset_left (H.project x) = H.remainder x := rfl

lemma project_left (x : Rows w (s∩a)) : H.project (embed w Set.inter_subset_left x) = x := by
  apply embed_injective w (Set.inter_subset_left (s:=s) (t:=a))
  rw [H.project_embed,H.keep]
  exact fun i hi => x.property.1 i (fun h => hi h.2)

end Leading

end DSWBlock.Phase.Dense

end

end zPdDivide
