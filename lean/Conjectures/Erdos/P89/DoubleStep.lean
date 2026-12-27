import Mathlib
import Conjectures.Erdos.P89.ThinMatches

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- DoubleStep -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Single (E : Finset ℂ) (T : Pair P F) (p : Place F.K) (k B : ℝ) :=
  ∀ b D, D ⊆ E → (∀ x ∈ D, ∀ y ∈ D, (T b).residue p x = (T b).residue p y) →
    (D.card:ℝ)*k ≤ B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Single.sub (h : Single E T p R M) (ha : A ⊆ E) : Single A T p R M :=
  fun b D hd => h b _ (hd.trans ha)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Single.weaken (h : Single E T p R M) (hr : r ≤ R) (hm : M ≤ N) :
    Single E T p r N :=
  fun b D hd hx => (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans ((h b D hd hx).trans hm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Single.bin_size (h : Single E T p (w^100) (N*Z^500)) (hz : 1 ≤ Z)
    (hw : Z^1024 ≤ w) (hn : 0 ≤ N) (b : Bool) (a : Res p) :
    ((bin E ((T b).residue p) a).card:ℝ) ≤ N/w^80 := by
  have hw' := (one_le_pow₀ hz).trans hw
  have hh := h b _ (bin_sub E ((T b).residue p) a) (fun _ hx _ hy =>
    (mem_bin.mp hx).2.trans (mem_bin.mp hy).2.symm)
  have hs : Z^500 ≤ w^20 := (pow_le_pow_right₀ hz (by decide)).trans
    (hw.trans (le_self_pow₀ hw' (by decide)))
  apply (le_div_iff₀ (by positivity : 0 < w^80)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < w^20)
  rw [mul_assoc,← pow_add]
  exact hh.trans (mul_le_mul_of_nonneg_left hs hn)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Fields (ps : ι → Place F.K) := fun i => Res (ps i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def vec (axes : ι → Pair P F) (ps : ι → Place F.K) (c : ι → Bool) (x : ℂ) :
    Space (Fields ps) := fun i => (axes i (c i)).residue (ps i) x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def turn (o : Bool) (c : ι → Bool) : ι → Bool := fun i => side o (c i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def SplitAt (U : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K) (o : Bool)
    (g : Motion) := Movable o U g ∧ ¬ ∀ i, Straight (axes i) (ps i) o g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma split_exceptions (hu : U ⊆ P) (he : E ⊆ U) (hz : 1 ≤ Z)
    (hw : Z^1024 ≤ w) (hn : 0 ≤ N)
    (hc : (Fintype.card ι:ℝ)*2 ≤ Z/1024)
    (hi : ∀ i, U ⊆ (axes i).common (ps i) P)
    (hs : ∀ i, Single E (axes i) (ps i) (w^100) (N*Z^500)) (o : Bool) :
    Exceptions o E N Z w (SplitAt U axes ps o) := by
  refine ⟨ι × Bool,inferInstance,(fun j => Res (ps j.1)),
    (fun j => (axes j.1 j.2).residue (ps j.1)),
    (fun j => (axes j.1 (side o (!j.2))).residue (ps j.1)),?_,
    (fun j => (hs j.1).bin_size hz hw hn j.2),
    (fun j => (hs j.1).bin_size hz hw hn _),?_⟩
  · simpa using hc
  · rintro g ⟨hg,hh⟩
    obtain ⟨i,ht⟩ := not_forall.mp hh
    obtain ⟨b,hb⟩ := tilt_force hg hu he (hi i) ht
    exact ⟨(i,b),hb⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma vec_affine (h : Movable o U g) (hu : U ⊆ P) (he : E ⊆ U)
    (hi : ∀ i, U ⊆ (axes i).common (ps i) P)
    (ht : ∀ i, Straight (axes i) (ps i) o g) (c : ι → Bool) :
    ∃ ρ : Moves (Fields ps), Aligns o E E (vec axes ps c) (vec axes ps (turn o c)) g (ρ • ·) := by
  choose ρ _ hρ using fun i => (ht i).affine h hu (hi i) (c i)
  exact ⟨ρ,fun x hx => funext fun i => hρ i _ (hit_sub he hx)⟩
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma vec_target (h : Movable o U g) (hu : U ⊆ P) (he : E ⊆ U)
    (hi : ∀ i, U ⊆ (axes i).common (ps i) P) (ha : A ⊆ E)
    (hc : Constant (vec axes ps c) A univ) :
    ∃ c', Forced o A E g (vec axes ps c') := by
  have hh (i) : ∃ b, Forced o A E g ((axes i b).residue (ps i)) := by
    by_cases ht : Straight (axes i) (ps i) o g
    · obtain ⟨ρ,_,hρ⟩ := ht.affine h hu (hi i) (c i)
      refine ⟨side o (c i),?_⟩
      rcases A.eq_empty_or_nonempty with h₀|⟨y,hy⟩
      · exact ⟨0,by simp [hit,h₀]⟩
      refine ⟨ρ • (vec axes ps c y i),fun x hx => ?_⟩
      have ht' := hρ x (mem_filter.mpr ⟨he (ha (mem_filter.mp hx).1),he (mem_filter.mp hx).2⟩)
      exact ht'.trans (congrArg (ρ • ·) (hc x (mem_filter.mp hx).1 y hy i (mem_univ i)))
    · obtain ⟨b,_,a,hb⟩ := tilt_force h hu he (hi i) ht
      exact ⟨_,a,fun x hx => hb _ (mem_filter.mpr ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)⟩
  unfold Forced at hh
  choose c' a ha' using hh
  exact ⟨c',a,fun _ hx => funext fun i => ha' i _ hx⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def duplex (T : Pair P F) (p : Place F.K) (c : Bool) (x : ℂ) : Space (Twin (Res p)) :=
  fun b => (T (side c b)).residue p x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma side_pair (o c b : Bool) : side o (side c b) = side (side o c) b := by
  cases o <;> cases c <;> cases b <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma opposite (c b : Bool) : side c (!b) = !(side c b) := by
  cases c <;> cases b <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma same_side (c b : Bool) : side c (side c b) = b := by
  cases c <;> cases b <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Straight.dual (ht : Straight T p o g) (h : Movable o U g) (hu : U ⊆ P)
    (he : E ⊆ U) (hi : U ⊆ T.common p P) (c : Bool) :
    ∃ ρ : Moves (Twin (Res p)), Reciprocal ρ ∧
      Aligns o E E (duplex T p c) (duplex T p (side o c)) g (ρ • ·) := by
  choose ρ hs hρ using fun b => ht.affine h hu hi (side c b)
  refine ⟨ρ,?_,?_⟩
  · change (ρ false).slope * (ρ true).slope = 1
    rw [hs,hs,← red_mul (ht _).le (ht _).le,
      show side c true = !(side c false) from opposite c false,mult_pair T h hu,red_one]
  · intro x hx
    apply funext
    intro b
    have hy := hρ b _ (hit_sub he hx)
    rw [side_pair] at hy
    exact hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Aligns.forces {ι : Type} [Fintype ι] {V : ι → Type}
    {X Y : ℂ → Space V} {σ : Space V → Space V} (h : Aligns o E E X Y g σ)
    (ha : A ⊆ E) (hne : A.Nonempty) (hc : Constant X A univ) :
    Forced o A E g Y := by
  obtain ⟨y,hy⟩ := hne
  refine ⟨σ (X y),fun x hx => ?_⟩
  exact (h _ (mem_filter.mpr ⟨ha (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)).trans
    (congrArg σ (funext fun i => hc x (mem_filter.mp hx).1 y hy i (mem_univ _)))
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

variable {m : ℕ}

structure Window (m : ℕ) (N Z w H M : ℝ) : Prop where
  dim : 2 ≤ m
  base : 2048 ≤ Z
  far : Z^1024 ≤ w
  large : w^100 ≤ M
  size : M ≤ N
  reserve : M*Z^202 ≤ H
  dims : (m:ℝ)*2 ≤ Z/1024
  parts : (2:ℝ)^m ≤ Z/1024
  weight : (2:ℝ)*5^m ≤ Z
  powers : ((2:ℝ)*5^m)^m ≤ Z
  ready : Adequate (2*m) (Z^1024) (w^100)

namespace Window
variable (a : Window m N Z w H M)
include a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma z1 : 1 ≤ Z := by linarith [a.base]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma zp : 0 < Z := zero_lt_one.trans_le a.z1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma zpow {n : ℕ} (h : n ≤ 1024) : Z^n ≤ w :=
  (pow_le_pow_right₀ a.z1 h).trans a.far
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma zw : Z ≤ w := (le_self_pow₀ a.z1 (by decide)).trans a.far
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma w1 : 1 ≤ w := a.z1.trans a.zw
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma wp : 0 < w := zero_lt_one.trans_le a.w1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mp : 0 < M := (pow_pos a.wp _).trans_le a.large
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma np : 0 < N := a.mp.trans_le a.size
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma fee : 10 ≤ Z^1024 :=
  le_trans (by linarith [a.base] : 10 ≤ Z) (le_self_pow₀ a.z1 (by decide))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma room : w^80 ≤ N :=
  (pow_le_pow_right₀ a.w1 (by decide)).trans (a.large.trans a.size)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma start : w^50 ≤ H :=
  (pow_le_pow_right₀ a.w1 (by decide)).trans (a.large.trans
    ((le_mul_of_one_le_right a.mp.le (one_le_pow₀ a.z1)).trans a.reserve))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma budget (h : r ≤ M*Z^2) : r*Z^200 ≤ H := by
  apply le_trans (mul_le_mul_of_nonneg_right h (pow_nonneg a.zp.le _))
  rw [mul_assoc,← pow_add]
  exact a.reserve
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sufficient (h : r ≤ M) : r*Z^200 ≤ H :=
  a.budget (h.trans (le_mul_of_one_le_right a.mp.le (one_le_pow₀ a.z1)))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma high (h : r ≤ w^210) : r ≤ (w^100)^(2*m) := by
  rw [← pow_mul]
  exact h.trans (pow_le_pow_right₀ a.w1 (by have := a.dim; omega))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma label_count {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ m) :
    (Fintype.card (ι → Bool):ℝ) ≤ Z/1024 := by
  rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans a.parts
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma defects {ι : Type} [Fintype ι] (h : Fintype.card ι ≤ m) :
    (Fintype.card ι:ℝ)*2 ≤ Z/1024 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 2)).trans a.dims
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma massFloor (hr : 0 < r) (h : N/r*w^100 ≤ N*Z^500) : w^100 ≤ r*Z^500 := by
  have hn := a.np
  rw [div_mul_eq_mul_div,div_le_iff₀ hr,mul_assoc] at h
  rw [mul_comm r]
  exact le_of_mul_le_mul_left h hn
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma thin (hr : 0 < r) (h : w^100 ≤ r*Z^500) : w^80 ≤ r := by
  have hw := a.wp
  apply le_of_mul_le_mul_right _ (pow_pos hw 20)
  rw [← pow_add]
  exact h.trans (mul_le_mul_of_nonneg_left ((a.zpow (by decide)).trans
    (le_self_pow₀ a.w1 (by decide))) hr.le)

end Window
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

structure Joint (U E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (m : ℕ) (Z w H M : ℝ) : Prop where
  window : Window m P.card Z w H M
  hu : U ⊆ P
  he : E ⊆ U
  nonempty : Nonempty ι
  dim : Fintype.card ι ≤ m
  floor : ∀ i, w^100 ≤ (prime (ps i):ℝ)
  diff : Function.Injective (fun i => prime (ps i))
  top : 2 ≤ Fintype.card ι → ∀ i, (prime (ps i):ℝ) ≤ w^200
  integ : ∀ i, U ⊆ (axes i).common (ps i) P
  single : ∀ i, Single E (axes i) (ps i) (w^100) (P.card*Z^500)
  proper : ∀ c J, J ≠ univ → Limited E (vec axes ps c) J (moduli (Fields ps) J) (P.card*Z^500)

namespace Joint
variable (a : Joint U E axes ps m Z w H M)
include a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma floor_mass (h : Top E (vec axes ps) P.card r) : w^100 ≤ r*Z^500 := by
  obtain ⟨c,A,_,hc,heq⟩ := h.major
  obtain ⟨i⟩ := a.nonempty
  apply a.window.massFloor h.pos
  rw [← heq]
  exact a.single i (c i) _ ‹A ⊆ E› (fun x hx y hy => hc x hx y hy i (mem_univ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma measures (h : Top E (vec axes ps) P.card r) (c : ι → Bool) :
    Measures E (vec axes ps c) P.card r (w^100) (Z^500) := by
  refine ⟨Nat.cast_le.mpr (card_le_card (a.he.trans a.hu)),h.full c,?_,a.proper c⟩
  intro i A ha hc
  exact a.single i (c i) _ ha (fun x hx y hy => hc x hx y hy i (mem_singleton_self _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma cover (h : Top E (vec axes ps) P.card r)
    (hb : r*Z^500 ≤ moduli (Fields ps) univ) (ht : r ≤ (w^100)^(2*m))
    (c d : ι → Bool) :
    Covered E (vec axes ps c) (vec axes ps d) P.card r (Z^200) w := by
  have W := a.window
  have hz := W.zp
  have hs : Z^200*((2:ℝ)*5^m)^Fintype.card ι ≤ Z^300 := by
    calc
      _ ≤ Z^200*Z := by
        refine mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ ?_ a.dim).trans W.powers) (by positivity)
        exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
      _ = Z^201 := by ring
      _ ≤ _ := pow_le_pow_right₀ W.z1 (by decide)
  letI : ∀ i, Fintype (Fields ps i) := fun i => Fintype.ofFinite _
  apply Family.cover (A:=Z^1024) (B:=Z^500) (Q:=Z^300) (d:=2*5^m) (b:=2*m)
  refine ⟨W.np,h.pos,by positivity,one_le_pow₀ W.z1,W.fee,pow_le_pow_right₀ W.z1 (by decide),
    W.w1,Nat.mul_le_mul_left 2 a.dim,W.zpow (by decide),?_,?_,hs,pow_le_pow_right₀ W.z1 (by decide),
    ?_,W.weight.trans (le_self_pow₀ W.z1 (by decide)),a.floor_mass h,hb,a.floor,a.diff,ht,?_,
    W.ready,a.measures h c,a.measures h d⟩
  · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) a.dim).trans
      (W.parts.trans ((by linarith : Z/1024 ≤ Z).trans W.zw))
  · exact hs.trans_lt (pow_lt_pow_right₀ (by linarith [W.base]) (by decide))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) a.dim) (by norm_num)
  · intro hh i
    rw [← pow_mul]
    exact a.top hh i

end Joint
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Window.count_vec (a : Window m N Z w H M) (h : Fintype.card ι ≤ m) :
    (Fintype.card (ι → Bool):ℝ) ≤ Z/1024 := by
  rw [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans a.parts

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Joint.step (a : Joint U E axes ps m Z w H M)
    (hR : 0 ≤ R) (hm : R ≤ M) (hq : R ≤ moduli (Fields ps) univ)
    (ht : R ≤ (w^100)^(2*m))
    (h : ¬ ∀ c, Limited E (vec axes ps c) univ R (P.card*Z^500)) :
    Step P U E Z w H := by
  let _ : ∀ i, Fintype (Fields ps i) := fun i => Fintype.ofFinite _
  have W := a.window
  have hz := W.zp
  obtain ⟨r,hmax,hr⟩ := take_largest W.np (by positivity : 0 < Z^500) hR h
  have hr' := (le_mul_of_one_le_right hmax.pos.le (one_le_pow₀ (n:=500) W.z1)).trans hr.le
  have ex := split_exceptions a.hu a.he W.z1 W.far W.np.le (W.defects a.dim) a.integ a.single
  refine Top.step (F:=Fields ps) (τ:=ι → Bool) (S:=vec axes ps) (H:=H) (w:=w) hmax W.np a.he W.base W.start (W.sufficient (hr'.trans hm))
    (W.count_vec (ι:=ι) a.dim) ?_ ?_
  · intro i o
    have cov := a.cover hmax (hr.le.trans hq) (hr'.trans ht) i (turn o i)
    refine ⟨_,(fun _ => True),_,cov.restrict _,ex o,fun g hg => ?_⟩
    by_cases hs : ∀ j, Straight (axes j) (ps j) o g
    · obtain ⟨ρ,hρ⟩ := vec_affine hg a.hu a.he a.integ hs i
      exact .inr ⟨ρ,trivial,hρ⟩
    · exact .inl ⟨hg,hs⟩
  · exact fun i A ha hi _ o => ⟨_,ex o,fun _ hg => .inr (vec_target hg a.hu a.he a.integ ha hi)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Single.vec_unit (h : ∀ c, Limited E
    (vec (fun _ : Unit => T) (fun _ => p) c) univ R N) : Single E T p R N := by
  intro b A ha hh
  exact h (fun _ => b) A ha (fun x hx y hy _ _ => hh _ hx _ hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem single_step (a : Window m P.card Z w H M)
    (hu : U ⊆ P) (he : E ⊆ U) (hi : U ⊆ T.common p P)
    (hp : w^100 ≤ (prime p:ℝ)) (hs : Single E T p (w^100) (P.card*Z^500))
    (h : ¬ Single E T p (min (prime p:ℝ) (min (w^200) M)) (P.card*Z^500)) :
    Step P U E Z w H := by
  have h' : Joint U E (fun _ : Unit => T) (fun _ => p) m Z w H M := by
    refine ⟨a,hu,he,inferInstance,by simpa using (show 1 ≤ m by have := a.dim; omega),
      fun _ => hp,fun _ _ _ => Subsingleton.elim ..,by simp,fun _ => hi,fun _ => hs,?_⟩
    intro c J hj D hd _
    have h0 : J = ∅ := by
      by_contra h'
      obtain ⟨i,hi'⟩ := nonempty_iff_ne_empty.mpr h'
      exact hj (eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi')
    rw [h0,moduli,prod_empty,mul_one]
    exact (Nat.cast_le.mpr (card_le_card (hd.trans (he.trans hu)))).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ a.z1))
  have hw := a.wp
  have := a.mp
  refine h'.step (R:=min (prime p:ℝ) (min (w^200) M)) (by positivity) ((min_le_right _ _).trans (min_le_right ..))
    ?_ ?_ (fun hv => h (Single.vec_unit hv))
  · simpa [moduli,Fields,prime] using
      (min_le_left (prime p:ℝ) (min (w^200) M))
  · exact a.high ((min_le_right _ _).trans ((min_le_left _ _).trans
      (pow_le_pow_right₀ a.w1 (by decide))))
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

structure DoubleTest (U E : Finset ℂ) (T : Pair P F) (p : Place F.K)
    (m : ℕ) (Z w H M : ℝ) : Prop where
  window : Window m P.card Z w H M
  hu : U ⊆ P
  he : E ⊆ U
  floor : w^100 ≤ (prime p:ℝ)
  top : (prime p:ℝ) ≤ w^200
  ceiling : (prime p:ℝ) ≤ M
  integ : U ⊆ T.common p P
  single : Single E T p (prime p) (P.card*Z^500)

namespace DoubleTest
variable (a : DoubleTest U E T p m Z w H M)
include a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mass (h : Top E (duplex T p) P.card r) : w^80 ≤ r := by
  obtain ⟨c,A,ha,hc,heq⟩ := h.major
  apply a.window.thin h.pos
  apply a.window.massFloor h.pos
  rw [← heq]
  exact a.single.weaken a.floor le_rfl (side c false) A ha
    (fun x hx y hy => hc x hx y hy false (mem_univ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma short (hr : r ≤ prime p*Z^2) : r ≤ w^210 := by
  refine hr.trans ((mul_le_mul a.top (a.window.zpow (by decide)) (sq_nonneg Z)
    (pow_nonneg a.window.wp.le _)).trans ?_)
  rw [← pow_succ]
  exact pow_le_pow_right₀ a.window.w1 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sliced (hr : r ≤ prime p*Z^2) (c i : Bool) :
    Limited E (duplex T p c) (univ.erase i) r (P.card*Z^1024) := by
  intro D hd heq
  have h := a.single (side c (!i)) D hd (fun x hx y hy => heq x hx y hy (!i) (by cases i <;> simp))
  calc
    _ ≤ D.card * ((prime p:ℝ)*Z^2) := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)
    _ ≤ (P.card * Z^500)*Z^2 := by rw [← mul_assoc]; gcongr
    _ ≤ _ := by
      rw [mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ a.window.z1 (by decide))
        (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bounds (h : Top E (duplex T p) P.card r) (hr : r ≤ prime p*Z^2) (c : Bool) :
    Bounds E (duplex T p c) P.card r (w^100) (Z^1024) := by
  refine ⟨Nat.cast_le.mpr (card_le_card (a.he.trans a.hu)),h.full c,?_,?_⟩
  · intro i D hd hd'
    exact a.single.weaken a.floor (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ a.window.z1 (by decide : 500 ≤ 1024)) (Nat.cast_nonneg _))
      (side c i) D hd (fun x hx y hy => hd' x hx y hy i (mem_singleton_self _))
  · intro i
    let _ := Fintype.ofFinite (Res p)
    apply (a.sliced hr c i).weaken (Subset.refl _) le_rfl
    have hz := a.window.zp
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      ((one_le_pow₀ a.window.w1).trans a.floor)) (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma cover (h : Top E (duplex T p) P.card r) (hr : r ≤ prime p*Z^2) (c d : Bool) :
    RestrictedCover E (duplex T p c) (duplex T p d) P.card r (Z^200) w Reciprocal := by
  have W := a.window; have hz := W.zp
  let _ := Fintype.ofFinite (Res p)
  exact twin_cover W.np h.pos W.w1 W.fee (by positivity) (pow_le_pow_right₀ W.z1 (by decide))
    (W.ready 2 (by have := W.dim; omega) _ h.pos (W.high (a.short hr)))
    a.floor (a.mass h) (hr.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ W.z1 (by decide)) (Nat.cast_nonneg _)))
    (a.bounds h hr c) (a.bounds h hr d) (a.sliced hr c)

end DoubleTest
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ps : ι → Place F.K}
    {axes : ι → Pair P F} {c : ι → Bool} {m : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Both (E : Finset ℂ) (T : Pair P F) (p : Place F.K) (Z : ℝ) :=
  ∀ c, Limited E (duplex T p c) univ (prime p*Z^2) P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Both.sub (h : Both E T p Z) (ha : A ⊆ E) : Both A T p Z := by
  let _ := Fintype.ofFinite (Res p)
  exact fun c => (h c).sub ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem DoubleTest.step (a : DoubleTest U E T p m Z w H M) (h : ¬ Both E T p Z) :
    Step P U E Z w H := by
  have W := a.window
  have hz := W.zp
  let _ := Fintype.ofFinite (Res p)
  have hbad : ¬ ∀ c, Limited E (duplex T p c) univ (prime p*Z^2) (P.card*(1:ℝ)) := by
    rw [mul_one]; exact h
  obtain ⟨r,hmax,hr⟩ := take_largest W.np zero_lt_one (by positivity) hbad
  rw [mul_one] at hr
  have hH := W.budget (hr.le.trans (mul_le_mul_of_nonneg_right a.ceiling (sq_nonneg _)))
  have hi : (Fintype.card Bool:ℝ) ≤ Z/1024 := by
    rw [Fintype.card_bool,Nat.cast_ofNat]; linarith [W.base]
  let q := fun o g => Movable o U g ∧ ¬ Straight T p o g
  have hex (o) : Exceptions o E P.card Z w (q o) := by
    have hs := (a.single.weaken a.floor le_rfl).bin_size W.z1 W.far W.np.le
    exact ⟨Bool,inferInstance,(fun _ => Res p),(fun b => (T b).residue p),
      (fun b => (T (side o (!b))).residue p),hi,hs,(fun _ => hs _),
      fun _ hg => tilt_force hg.1 a.hu a.he a.integ hg.2⟩
  refine hmax.step W.np a.he W.base W.start hH hi ?_ ?_
  · intro i o
    refine ⟨_,_,_,a.cover hmax hr.le i (side o i),hex o,fun g hg => ?_⟩
    by_cases ht : Straight T p o g
    · exact .inr (ht.dual hg a.hu a.he a.integ i)
    · exact .inl ⟨hg,ht⟩
  · intro i A ha hc heq o
    refine ⟨_,hex o,fun g hg => ?_⟩
    have hr' := hmax.pos
    by_cases ht : Straight T p o g
    · obtain ⟨ρ,_,hh⟩ := ht.dual hg a.hu a.he a.integ i
      exact .inr ⟨_,hh.forces ha (card_pos.mp (Nat.cast_pos.mp
        (heq.symm ▸ div_pos W.np hr'))) hc⟩
    · refine .inl ⟨⟨hg,ht⟩,?_⟩
      rw [heq]
      exact le_trans (div_mul_cancel₀ (P.card:ℝ) hr'.ne').symm.le
        (mul_le_mul_of_nonneg_left (a.short hr.le) (div_pos W.np hr').le)
end Erdos89.Classes

end
end


/- Advance -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def block (I : Finset ι) (ps : ι → Place F.K) (w M : ℝ) : Finset ι :=
  I.filter fun i => w^100 ≤ (prime (ps i):ℝ) ∧ (prime (ps i):ℝ) ≤ w^200 ∧
    (prime (ps i):ℝ) ≤ M

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def prodP (ps : ι → Place F.K) (J : Finset ι) : ℝ := ∏ j ∈ J, (prime (ps j):ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def share (T : Pair P F) (p : Place F.K) (D : Finset ℂ) :=
  ∃ b, ∀ x ∈ D, ∀ y ∈ D, (T b).residue p x = (T b).residue p y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def JointCap (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (J : Finset ι) (M Z : ℝ) :=
  ∀ D ⊆ E, (∀ i ∈ J, share (axes i) (ps i) D) →
    (D.card:ℝ)*min (prodP ps J) M ≤ P.card*Z^500

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Many (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m : ℕ) (M Z : ℝ) :=
  ∀ J ⊆ I, J.card ≤ m → Set.InjOn (fun i => prime (ps i)) ↑J → JointCap E axes ps J M Z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma JointCap.sub (h : JointCap E axes ps J M Z) (ha : A ⊆ E) :
    JointCap A axes ps J M Z :=
  fun D hd => h D (hd.trans ha)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Many.sub (h : Many E axes ps I m M Z) (ha : A ⊆ E) :
    Many A axes ps I m M Z :=
  fun J hj hc hi => (h J hj hc hi).sub ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma prodP_restrict (K : Finset J) :
    prodP ps (K.image Subtype.val) = moduli (Fields (fun i : J => ps i)) K := by
  unfold prodP
  rw [prod_image Subtype.val_injective.injOn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma prodP_all (ps : ι → Place F.K) (J : Finset ι) :
    prodP ps J = moduli (Fields (fun i : J => ps i)) univ := by
  have := prodP_restrict (ps:=ps) (univ : Finset J)
  rw [← attach_eq_univ,attach_image_val] at this
  exact this

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma joint_of_labels (h : ∀ c, Limited E
    (vec (fun i : J => axes i) (fun i : J => ps i) c) univ (min (prodP ps J) M)
      (P.card*Z^500)) : JointCap E axes ps J M Z := by
  intro D hd hs
  choose c hc using fun i : J => hs i i.property
  exact h c D hd (fun x hx y hy i _ => hc i x hx y hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma share_of_labels {K : Finset J} {c : J → Bool}
    (h : Constant (vec (fun i : J => axes i) (fun i : J => ps i) c) D K) :
    ∀ i ∈ K.image Subtype.val, share (axes i) (ps i) D := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact ⟨c j,fun x hx y hy => h x hx y hy j hj⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma jointCap_empty (ha : E ⊆ P) (hz : 1 ≤ Z) :
    JointCap E axes ps ∅ M Z := by
  intro D hd _
  have hq : min (prodP ps ∅) M ≤ 1 := by simp [prodP]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hq).trans
    ((Nat.cast_le.mpr (card_le_card (hd.trans ha))).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hz)))
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma prime_product_pos (ps : ι → Place F.K) (J : Finset ι) :
    0 < prodP ps J := by
  unfold prodP
  apply prod_pos
  intro j _
  let _ := Fintype.ofFinite (Res (ps j))
  exact Symmetry.prime_pos _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma proper_limits (hf : ¬ JointCap E axes ps J M Z)
    (h : ∀ K, K ⊂ J → JointCap E axes ps K M Z)
    (c : J → Bool) (D : Finset J) (hd : D ≠ univ) :
    Limited E (vec (fun i : J => axes i) (fun i : J => ps i) c) D
      (moduli (Fields (fun i : J => ps i)) D) (P.card*Z^500) := by
  have hs : D.image Subtype.val ⊂ J := by
    refine ssubset_iff_of_subset ?_ |>.mpr ?_
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact i.property
    · obtain ⟨i,hi⟩ := not_forall.mp (fun hh => hd (eq_univ_of_forall hh))
      refine ⟨i,i.property,?_⟩
      intro hx
      obtain ⟨j,hj,he⟩ := mem_image.mp hx
      exact hi ((Subtype.ext he : j = i) ▸ hj)
  have hh := h _ hs
  rw [← prodP_restrict]
  have hp : prodP ps (D.image Subtype.val) ≤ M := by
    by_contra! hb
    apply hf
    intro A ha hm
    have hq := hh A ha (fun i hi => hm i (hs.1 hi))
    rw [min_eq_right hb.le] at hq
    exact (mul_le_mul_of_nonneg_left (min_le_right _ M) (Nat.cast_nonneg _)).trans hq
  intro A ha hc
  simpa only [min_eq_left hp] using hh A ha (share_of_labels hc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma many_fails (h : ¬ Many E axes ps I m M Z) :
    ∃ J ⊆ I, J.card ≤ m ∧ Set.InjOn (fun i => prime (ps i)) ↑J ∧
      (¬ JointCap E axes ps J M Z) ∧ ∀ K, K ⊂ J → JointCap E axes ps K M Z := by
  unfold Many at h
  push Not at h
  obtain ⟨J,hj,hc,hi,hf⟩ := h
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : ∀ K, K ⊂ J → JointCap E axes ps K M Z
    · exact ⟨J,hj,hc,hi,hf,h⟩
    push Not at h
    obtain ⟨K,hk,hh⟩ := h
    exact ih K hk (hk.1.trans hj) ((card_le_card hk.1).trans hc) (hi.mono hk.1) hh
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Integral (U : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι) :=
  ∀ i ∈ I, U ⊆ (axes i).common (ps i) P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Prefix (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (R Z : ℝ) := ∀ i ∈ I, Single E (axes i) (ps i) (min (prime (ps i):ℝ) R) (P.card*Z^500)

structure Passed (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K) (I : Finset ι)
    (m : ℕ) (M Z : ℝ) : Prop where
  many : Many E axes ps I m M Z
  both : ∀ i ∈ I, Both E (axes i) (ps i) Z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Passed.sub (h : Passed E axes ps I m M Z) (ha : A ⊆ E) :
    Passed A axes ps I m M Z :=
  ⟨h.many.sub ha,fun _ hi => (h.both _ hi).sub ha⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Prefix.sub (h : Prefix E axes ps I R Z) (ha : A ⊆ E) :
    Prefix A axes ps I R Z := fun _ hi => (h _ hi).sub ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Prefix.here (h : Prefix E axes ps I (w^100) Z) (hi : i ∈ block I ps w M) :
    Single E (axes i) (ps i) (w^100) (P.card*Z^500) := by
  obtain ⟨hi,hp,_⟩ := mem_filter.mp hi
  simpa only [min_eq_right hp] using h i hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Prefix.next (h : Prefix E axes ps I (min (w^200) M) Z) (hi : i ∈ block I ps w M) :
    Single E (axes i) (ps i) (prime (ps i)) (P.card*Z^500) := by
  obtain ⟨hi,_,hp,hm⟩ := mem_filter.mp hi
  simpa only [min_eq_left (le_min hp hm)] using h i hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Prefix.mono (h : Prefix E axes ps I R Z) (ht : t ≤ R) :
    Prefix E axes ps I t Z :=
  fun i hi => (h i hi).weaken (min_le_min le_rfl ht) le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem many_step (a : Window m P.card Z w H M)
    (hu : U ⊆ P) (he : E ⊆ U) (hi : Integral U axes ps I)
    (hs : Prefix E axes ps I (w^100) Z)
    (h : ¬ Many E axes ps (block I ps w M) m M Z) : Step P U E Z w H := by
  obtain ⟨J,hj,hc,hd,hf,hp⟩ := many_fails h
  have hj' (i : J) := mem_filter.mp (hj i.property)
  have hn : J.Nonempty := nonempty_iff_ne_empty.mpr (fun h0 =>
    hf (h0.symm ▸ jointCap_empty (he.trans hu) a.z1))
  have hJ : Joint U E (fun i : J => axes i) (fun i : J => ps i) m Z w H M :=
    ⟨a,hu,he,hn.to_subtype,by simpa using hc,fun i => (hj' i).2.1,
      fun i j heq => Subtype.ext (hd i.property j.property heq),
      fun _ i => (hj' i).2.2.1,fun i => hi i (hj' i).1,fun i => hs.here (hj i.property),
      proper_limits hf hp⟩
  have hq : min (prodP ps J) M ≤ moduli (Fields (fun i : J => ps i)) univ :=
    (min_le_left _ _).trans_eq (prodP_all ps J)
  have hm := a.mp; have hq' := prime_product_pos ps J
  refine hJ.step (by positivity) (min_le_right ..) hq ?_ (fun h => hf (joint_of_labels h))
  let _ : ∀ i : J, Fintype (Res (ps i)) := fun i => Fintype.ofFinite _
  apply hq.trans
  apply moduli_le (one_le_pow₀ a.w1)
  · intro i
    rw [← pow_mul]
    exact (hj' i).2.2.1
  · simpa using hc
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma advance_step (a : Window m P.card Z w H M)
    (hu : U ⊆ P) (he : E ⊆ U) (hi : Integral U axes ps I)
    (hs : Prefix E axes ps I (w^100) Z)
    (h : ¬ Prefix E axes ps I (min (w^200) M) Z) : Step P U E Z w H := by
  unfold Prefix at h
  push Not at h
  obtain ⟨i,hi',hf⟩ := h
  have hb := hs i hi'
  by_cases hp : w^100 ≤ (prime (ps i):ℝ)
  · rw [min_eq_right hp] at hb
    exact single_step a hu he (hi i hi') hp hb hf
  · rw [min_eq_left (le_of_not_ge hp)] at hb
    exact (hf (hb.weaken (min_le_left ..) le_rfl)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pass_step (a : Window m P.card Z w H M)
    (hu : U ⊆ P) (he : E ⊆ U) (hi : Integral U axes ps I)
    (hs : Prefix E axes ps I (min (w^200) M) Z)
    (h : ¬ Passed E axes ps (block I ps w M) m M Z) : Step P U E Z w H := by
  by_cases hh : Many E axes ps (block I ps w M) m M Z
  · have h' : ¬ ∀ i ∈ block I ps w M, Both E (axes i) (ps i) Z := fun hb => h ⟨hh,hb⟩
    push Not at h'
    obtain ⟨i,hj,hf⟩ := h'
    obtain ⟨hi',hp,ht,hm⟩ := mem_filter.mp hj
    exact DoubleTest.step ⟨a,hu,he,hp,ht,hm,hi i hi',hs.next hj⟩ hf
  · exact many_step a hu he hi (hs.mono (le_min
      (pow_le_pow_right₀ a.w1 (by decide)) a.large)) hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem advance (a : Window m P.card Z w H M)
    (hu : U ⊆ P) (he : E ⊆ U) (hi : Integral U axes ps I)
    (hs : Prefix E axes ps I (w^100) Z) :
    ∃ A, Reduced P U E A Z w H ∧ Prefix A axes ps I (min (w^200) M) Z ∧
      Passed A axes ps (block I ps w M) m M Z := by
  apply finish_tests
  intro D hd hf
  by_cases hh : Prefix D axes ps I (min (w^200) M) Z
  · exact pass_step a hu (hd.trans he) hi hh (fun hh' => hf ⟨hh,hh'⟩)
  exact advance_step a hu (hd.trans he) hi (hs.sub hd) hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma start_prefix {J₀ : ℝ} (h : Normalized P U I ps axes J₀) (he : E ⊆ U)
    (hz : 1 ≤ Z) (hr : 0 ≤ R) (hh : R ≤ J₀) :
    Prefix E axes ps I R Z := by
  intro i hi b A ha hx
  rcases A.eq_empty_or_nonempty with h0|⟨x,hx'⟩
  · simp only [h0,card_empty,Nat.cast_zero,zero_mul]; positivity
  have h' := h.diffuse i hi b ((axes i b).residue (ps i) x)
  have hsub : A ⊆ U.filter (fun y => (axes i b).residue (ps i) y =
      (axes i b).residue (ps i) x) :=
    fun y hy => mem_filter.mpr ⟨he (ha hy),hx _ hy _ hx'⟩
  exact (mul_le_mul (Nat.cast_le.mpr (card_le_card hsub)) ((min_le_right ..).trans hh)
    (le_min (Nat.cast_nonneg _) hr) (Nat.cast_nonneg _)).trans
      (h'.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hz)))
end Erdos89.Classes

end
end


/- BoxClasses -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {u v : ℝ} {k l : ℕ} {live : Finset ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Windows (m : ℕ) (N Z u H M : ℝ) :=
  Window m N Z u H M ∧ ∀ w, u ≤ w → w^100 ≤ M → Window m N Z w H M

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma windows_exponent (m : ℕ) (hm : 2 ≤ m) :
    ∃ a : ℕ, 1024 ≤ a ∧ ∀ Z N H M : ℝ,
      2048 ≤ Z → (m:ℝ)*2 ≤ Z/1024 → (2:ℝ)^m ≤ Z/1024 →
      (2:ℝ)*5^m ≤ Z → ((2:ℝ)*5^m)^m ≤ Z → (10:ℝ)^(2*(2*m)) ≤ Z →
      (Z^a)^100 ≤ M → M ≤ N → M*Z^202 ≤ H → Windows m N Z (Z^a) H M := by
  obtain ⟨e,he⟩ := adequate_exponent (2*m)
  let a := 1024*(e+1)
  have ha : 1024 ≤ a := by unfold a; omega
  refine ⟨a,ha,?_⟩
  intro Z N H M hz hd hparts hr hpow hf hl hs hH
  have hz' : 1 ≤ Z := by linarith
  have hv := le_self_pow₀ hz' (by decide : (1024:ℕ) ≠ 0)
  have hw (w : ℝ) (hw : Z^a ≤ w) (hb : w^100 ≤ M) : Window m N Z w H M := by
    have h1 := (one_le_pow₀ hz').trans hw
    refine ⟨hm,hz,(pow_le_pow_right₀ hz' ha).trans hw,hb,hs,hH,hd,hparts,hr,hpow,
      he _ _ (by linarith) ?_ (hf.trans hv) (by positivity) ?_⟩
    · push_cast; linarith
    · rw [← pow_mul]
      exact (pow_le_pow_right₀ hz' (by unfold a; omega)).trans
        (hw.trans (le_self_pow₀ h1 (by decide)))
  exact ⟨hw _ le_rfl hl,hw⟩

structure History (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m : ℕ) (M Z w : ℝ) (live : Finset ℝ) : Prop where
  prefix_cap : Prefix E axes ps I (min (w^100) M) Z
  active : ∀ v ∈ live, 1 ≤ v ∧ Passed E axes ps (block I ps v M) m M Z
  pending : ∀ i ∈ I, (∀ v ∈ live, i ∉ block I ps v M) → min (w^100) M ≤ (prime (ps i):ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma History.next (h : History E axes ps I m M Z w live) (a : Window m P.card Z w H M)
    (ha : A ⊆ E) (hp : Prefix A axes ps I (min (w^200) M) Z)
    (hb : Passed A axes ps (block I ps w M) m M Z) :
    History A axes ps I m M Z (w^2) (insert w live) := by
  have he : (w^2)^100 = w^200 := by rw [← pow_mul]
  refine ⟨by rwa [he],?_,?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨a.w1,hb⟩
    · exact ⟨(h.active v hv).1,(h.active v hv).2.sub ha⟩
  · intro i hi hh
    have hl := h.pending i hi (fun v hv => hh _ (mem_insert_of_mem hv))
    rw [min_eq_left a.large] at hl
    rw [he]
    by_contra! ht
    exact hh _ (mem_insert_self _ _) (mem_filter.mpr ⟨hi,hl,
      (lt_min_iff.mp ht).1.le,(lt_min_iff.mp ht).2.le⟩)
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {u v : ℝ} {k l : ℕ} {live : Finset ℝ}

structure Piece where
  sideA : Finset ℂ
  rest : Finset ℂ
  mark : ℝ
  used : Finset ℝ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Piece.meets (j : Piece) (x y : ℂ) := x ∈ j.sideA ∧ y ∈ j.rest

structure SectionOK (U : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m k : ℕ) (M Z H : ℝ) (j : Piece) : Prop where
  sub : j.rest ⊆ U
  side : j.sideA ⊆ j.rest
  count : j.used.card ≤ k
  done : History j.rest axes ps I m M Z j.mark j.used
  loss : j.mark^100 < M → Window m P.card Z j.mark H M ∧
    ∀ {C o G}, Board P U C Z j.mark H o G →
      ∑ g ∈ G, num o j.sideA j.sideA g ^ 2 ≤ 4 * Local.scale P C/Z

structure Sections (U E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m k : ℕ) (M Z H : ℝ) (S : Finset Piece) : Prop where
  valid : ∀ j ∈ S, SectionOK U axes ps I m k M Z H j
  cover : ∀ x ∈ E, ∀ y ∈ E, ∃ j ∈ S, j.meets x y ∨ j.meets y x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Sections.cons {S : Finset Piece} (h : Sections U A axes ps I m k M Z H S)
    (he : E ⊆ U) (hr : Reduced P U E A Z w H) (a : Window m P.card Z w H M)
    (hk : live.card ≤ k) (hd : History E axes ps I m M Z w live) :
    Sections U E axes ps I m k M Z H (insert ⟨E \ A,E,w,live⟩ S) := by
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨he,sdiff_subset,hk,hd,fun _ => ⟨a,fun v => hr.saving he v⟩⟩
    exact h.valid _ hj
  · intro x hx y hy
    by_cases h₁ : x ∈ A
    · by_cases h₂ : y ∈ A
      · obtain ⟨j,hj,hh⟩ := h.cover x h₁ y h₂
        exact ⟨j,mem_insert_of_mem hj,hh⟩
      exact ⟨_,mem_insert_self _ _,.inr ⟨mem_sdiff.mpr ⟨hy,h₂⟩,hx⟩⟩
    exact ⟨_,mem_insert_self _ _,.inl ⟨mem_sdiff.mpr ⟨hx,h₁⟩,hy⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Sections.finish (he : E ⊆ U) (hw : M ≤ w^100)
    (hk : live.card ≤ k) (hd : History E axes ps I m M Z w live) :
    Sections U E axes ps I m k M Z H {⟨E,E,w,live⟩} := by
  constructor
  · intro j hj
    obtain rfl := mem_singleton.mp hj
    exact ⟨he,Subset.refl _,hk,hd,fun h => (hw.not_gt h).elim⟩
  · exact fun _ hx _ hy => ⟨_,mem_singleton_self _,.inl ⟨hx,hy⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Complete (E : Finset ℂ) (axes : ι → Pair P F) (ps : ι → Place F.K)
    (I : Finset ι) (m k : ℕ) (M Z : ℝ) :=
  Prefix E axes ps I M Z ∧ ∃ live : Finset ℝ, live.card ≤ k ∧
    (∀ v ∈ live, 1 ≤ v ∧ Passed E axes ps (block I ps v M) m M Z) ∧
    ∀ i ∈ I, (prime (ps i):ℝ) < M → ∃ v ∈ live, i ∈ block I ps v M

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma History.finish (h : History E axes ps I m M Z w live)
    (hw : M ≤ w^100) (hk : live.card ≤ k) : Complete E axes ps I m k M Z := by
  refine ⟨by simpa only [min_eq_right hw] using h.prefix_cap,live,hk,h.active,?_⟩
  intro i hi hp
  by_contra! h'
  have hl := h.pending _ hi h'
  rw [min_eq_right hw] at hl
  exact hp.not_ge hl
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

variable {u v : ℝ} {k l : ℕ} {live : Finset ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem run_windows (a : Windows m P.card Z u H M) (hu : U ⊆ P)
    (hi : Integral U axes ps I) (he : E ⊆ U) (hd : History E axes ps I m M Z w live)
    (hw : u ≤ w) (hk : live.card+l ≤ k) (hl : M ≤ (w^100)^(2^l)) :
    ∃ S B, S.card ≤ l+1 ∧ Sections U E axes ps I m k M Z H S ∧
      B ⊆ E ∧ Complete B axes ps I m k M Z ∧
      ∀ v : ℝ, 0 ≤ v → M ≤ v^100 → Reduced P U E B Z v H := by
  induction l generalizing E live w with
  | zero =>
    simp only [pow_zero,pow_one] at hl
    rw [Nat.add_zero] at hk
    exact ⟨_,E,by simp,Sections.finish he hl hk hd,Subset.refl _,
      hd.finish hl hk,fun _ _ _ => .refl⟩
  | succ l ih =>
    have hk' : live.card ≤ k := by omega
    by_cases hf : M ≤ w^100
    · exact ⟨_,E,by simp,Sections.finish he hf hk' hd,Subset.refl _,
        hd.finish hf hk',fun _ _ _ => .refl⟩
    have W := a.2 w hw (le_of_not_ge hf)
    have hp := hd.prefix_cap
    rw [min_eq_left W.large] at hp
    obtain ⟨A,hr,hp',hpass⟩ := advance W hu he hi hp
    have hl' : M ≤ ((w^2)^100)^(2^l) := by
      rw [← pow_mul,← pow_mul]
      rw [← pow_mul,pow_succ] at hl
      convert hl using 2
      ring
    have hi' : (insert w live).card+l ≤ k := by
      have := card_insert_le w live; omega
    obtain ⟨S,B,hS,hsec,hbe,hfin,hred⟩ := ih (hr.1.trans he)
      (hd.next W hr.1 hp' hpass) (hw.trans (le_self_pow₀ W.w1 (by decide))) hi' hl'
    refine ⟨_,B,(card_insert_le _ S).trans (Nat.add_le_add_right hS 1),
      hsec.cons he hr W hk' hd,hbe.trans hr.1,hfin,?_⟩
    intro v hv hc
    have hv' : w ≤ v := (pow_le_pow_iff_left₀ W.wp.le hv (by decide : 100 ≠ 0)).mp
      (W.large.trans hc)
    exact (hr.raise W.far hv').trans (hred v hv hc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem large_classes {J₀ : ℝ} (a : Windows m P.card Z u H M)
    (h : Normalized P U I ps axes J₀) (hs : u^100 ≤ J₀)
    (hp : ∀ i ∈ I, u^100 ≤ (prime (ps i):ℝ)) (hk : M ≤ (u^100)^(2^k)) :
    ∃ S B, S.card ≤ k+1 ∧ Sections U U axes ps I m k M Z H S ∧
      B ⊆ U ∧ Complete B axes ps I m k M Z ∧
      ∀ v : ℝ, 0 ≤ v → M ≤ v^100 → Reduced P U U B Z v H := by
  have hh : History U axes ps I m M Z u ∅ := by
    refine ⟨?_,by simp,fun i hi _ => (min_le_left ..).trans (hp i hi)⟩
    rw [min_eq_left a.1.large]
    exact start_prefix h (Subset.refl _) a.1.z1 (pow_nonneg a.1.wp.le _) hs
  exact run_windows a h.sub h.bounded (Subset.refl _) hh le_rfl (by simp) hk

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma normalize_sub {J₀ : ℝ} (h : Normalized P U I ps axes J₀) (he : E ⊆ U)
    (hj : 0 ≤ J₀) : Normalized P E I ps axes J₀ := by
  refine ⟨he.trans h.sub,fun _ hi => he.trans (h.bounded _ hi),?_⟩
  intro i hi b t
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hj) (h.diffuse i hi b t)
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ he))
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma num_false (P : Finset ℂ) (g : Motion) : num false P P g = Motion.mass P g := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pop_sq (P : Finset ℂ) (g : Motion) : pop (P ×ˢ P) g = num false P P g := by
  rw [num_pop]
  have ht : twist false = id := rfl
  rw [ht,image_id]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma square_upper {T : Finset Comparison} (h : Local.Good P H T)
    (hs : ∀ z ∈ T, z.1 ∈ A ×ˢ A) (ht : ∀ z ∈ T, z.2 ∈ A ×ˢ A) :
    (T.card:ℝ) ≤ ∑ g ∈ T.image ofPair, num false A A g ^ 2 := by
  have h' (z) (hz : z ∈ T) := mem_product.mp (hs z hz)
  have h'' (z) (hz : z ∈ T) := mem_product.mp (ht z hz)
  simpa only [pop_sq,sq] using motion_fibers h.all (fun z hz => mem_image_of_mem ofPair hz)
    (fun _ => A ×ˢ A) (fun _ => A ×ˢ A)
    (fun z hz => mem_product.mpr ⟨(h' z hz).1,(h'' z hz).1⟩)
    (fun z hz => mem_product.mpr ⟨(h' z hz).2,(h'' z hz).2⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma end_charge (a : Local.Regular P C H) (hz : 0 < Z) (hH : Z ≤ H)
    (hg : ∀ g ∈ G, Middle P H g) :
    H * ∑ g ∈ G, Motion.mass P g ≤ 8 * Local.scale P C / Z := by
  have hh := hz.trans_le hH
  have hc := a.pos
  have hl := log_scale (n:=P.card) (by exact_mod_cast a.nonempty)
  have hp := a.sparse.middle_first hc a.size hg
  rw [le_div_iff₀ hz]
  calc
    _ ≤ (∑ g ∈ G, Motion.mass P g) * H ^ 2 := by
      rw [mul_comm H,mul_assoc,sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH hh.le)
        (sum_nonneg fun _ _ => Nat.cast_nonneg _)
    _ ≤ _ := hp.trans (by
      unfold Local.scale
      nlinarith [mul_le_mul_of_nonneg_right hl
        (show 0 ≤ C*(P.card:ℝ)^3 by positivity)])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Reduced.cost (h : Reduced P U U A Z w H) (a : Local.Regular P C H)
    (hc : 1 ≤ C) (hu : U ⊆ P)
    (hz : 1024 ≤ Z) (hw : Z^1024 ≤ w) (hn : w^80 ≤ P.card)
    (hs : w^40 ≤ H) (hg : ∀ g ∈ G, Middle P H g) :
    ∑ g ∈ G, num false (U \ A) (U \ A) g ^ 2 ≤ 12 * Local.scale P C / Z := by
  have hz' : 1 ≤ Z := by linarith
  have hw' := (one_le_pow₀ hz').trans hw
  have hh := (le_self_pow₀ hz' (by decide : 1024 ≠ 0)).trans
    (hw.trans ((le_self_pow₀ hw' (by decide)).trans hs))
  let q := fun g => H ≤ num false U U g
  have hpc (g) : num false U U g ≤ Motion.mass P g := num_mono hu hu _ _
  have hmid : Board P U C Z w H false (G.filter q) := by
    refine ⟨a.sparse,hc,hz,hw,hn,hs,hu,fun g h => (hg _ (mem_filter.mp h).1).1,
      fun _ h => (mem_filter.mp h).2,?_⟩
    exact fun g h => (hpc g).trans ((hg _ (mem_filter.mp h).1).2.2.trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (hs.trans (le_self_pow₀ (hz'.trans hh) (by decide)))))
  have hs' := h.saving (Subset.refl _) hmid
  have h₀ : 0 < Z := by linarith
  have he := end_charge a h₀ hh hg
  rw [sum_filter] at hs'
  rw [mul_sum] at he
  refine le_trans ?_ ((add_le_add hs' he).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  split
  · exact le_add_of_nonneg_right (mul_nonneg (h₀.trans_le hh).le (Nat.cast_nonneg _))
  · rename_i h'
    have hle := num_mono (sdiff_subset (t:=A) (s:=U)) (sdiff_subset (t:=A) (s:=U)) false g
    rw [zero_add,sq]
    exact mul_le_mul (hle.trans (le_of_not_ge h')) (hle.trans (hpc g))
      (num_nn ..) (h₀.trans_le hh).le
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

open Spin Motion
open scoped ComplexConjugate

variable {P U E D A B : Finset ℂ} {g h : Motion} {G : Finset Motion} {o : Bool}
    {C Z w H R N r M : ℝ} {L₀ : Finset (Finset Segment)}

open FinitePlace Erdos89.Lattice

variable {F : StableField} {p : Place F.K} {T : Pair P F}
    {b : Bool} {x y : ℂ}

variable {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I J K : Finset ι} {m : ℕ} {i : ι} {t : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Reduced.few (h : Reduced P U U A Z w H) (a : Local.Regular P C H)
    (hc : 1 ≤ C) (hu : U ⊆ P)
    (hz : 1024 ≤ Z) (hw : Z^1024 ≤ w) (hn : w^80 ≤ P.card)
    (hs : w^40 ≤ H) (hR : 0 ≤ R)
    (hl : Local.RectLaw P H 1 (R^2) (12*Local.scale P C/Z)) :
    ((U \ A).card:ℝ)*R < P.card := by
  by_contra! hh
  have hb := (sdiff_subset (s:=U) (t:=A)).trans hu
  have ha : (P.card:ℝ)^2 ≤ R^2 * ((#((U \ A) ×ˢ (U \ A))):ℝ) := by
    rw [card_product,Nat.cast_mul,← sq,← mul_pow,mul_comm R]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hh _
  obtain ⟨T,ht,h1,h2,ht'⟩ := hl _ (product_subset_product hb hb) (Local.Tiled.rect _ _) ha
  exact ht'.not_ge ((square_upper ht.direct h1 h2).trans
    (h.cost a hc hu hz hw hn hs ht.direct.mid_image))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem box_classes {J₀ : ℝ} {k : ℕ} (a : Windows m P.card Z t H M)
    (h : Normalized P U I ps axes J₀) (hs : t^100 ≤ J₀)
    (hp : ∀ i ∈ I, t^100 ≤ (prime (ps i):ℝ)) (hk : M ≤ (t^100)^(2^k))
    (hc : 1 ≤ C) (hR : 0 ≤ R) (reg : Local.Regular P C H)
    (hl : Local.RectLaw P H 1 (R^2) (12*Local.scale P C/Z)) :
    ∃ B ⊆ U, ((U \ B).card:ℝ)*R < P.card ∧ Complete B axes ps I m k M Z := by
  obtain ⟨_,B,_,_,hb,hcomp,hred⟩ := large_classes a h hs hp hk
  let v := M^((1:ℝ)/100)
  have hm := a.1.mp
  have he : v^100 = M := by
    unfold v
    rw [← rpow_mul_natCast hm.le]
    norm_num
  have hv : 0 < v := by unfold v; positivity
  have ht : t ≤ v := (pow_le_pow_iff_left₀ a.1.wp.le hv.le (by decide : 100 ≠ 0)).mp
    (a.1.large.trans_eq he.symm)
  have hv' := a.2 v ht he.le
  exact ⟨B,hb,(hred v hv.le he.ge).few reg hc h.sub (by linarith [hv'.base])
    hv'.far hv'.room ((pow_le_pow_right₀ hv'.w1 (by decide)).trans hv'.start) hR hl,hcomp⟩
end Erdos89.Classes

end
end
