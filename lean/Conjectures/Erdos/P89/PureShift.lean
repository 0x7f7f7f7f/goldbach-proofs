import Mathlib
import Conjectures.Erdos.P89.NormalizePlaces

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- PureShift -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

structure Aff1 (F : Type*) [Field F] where
  u : Fˣ
  v : F
deriving DecidableEq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Aff1.ext {F : Type*} [Field F] {g h : Aff1 F} (hu : g.u = h.u) (hv : g.v = h.v) :
    g = h := by cases g; cases h; congr

namespace Aff1
variable {F : Type*} [Field F] {g h : Aff1 F} {x y : F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance [Fintype F] : Fintype (Aff1 F) :=
  Fintype.ofInjective (fun g => (g.u,g.v)) fun _ _ h =>
    Aff1.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def slope (g : Aff1 F) := (g.u : F)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tr (x : F) : Aff1 F := ⟨1,x⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance : One (Aff1 F) := ⟨⟨1,0⟩⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance : Mul (Aff1 F) := ⟨fun g h => ⟨g.u*h.u,g.u*h.v+g.v⟩⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance : Inv (Aff1 F) := ⟨fun g => ⟨g.u⁻¹,-((↑(g.u⁻¹) : F)*g.v)⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma one_u : (1 : Aff1 F).u = 1 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma one_v : (1 : Aff1 F).v = 0 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma mul_u (g h : Aff1 F) : (g*h).u = g.u*h.u := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma mul_v (g h : Aff1 F) : (g*h).v = g.u*h.v+g.v := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma inv_u (g : Aff1 F) : (g⁻¹).u = g.u⁻¹ := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma inv_v (g : Aff1 F) : (g⁻¹).v = -((↑(g.u⁻¹) : F)*g.v) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance : Group (Aff1 F) where
  one_mul g := by apply Aff1.ext <;> simp
  mul_one g := by apply Aff1.ext <;> simp
  mul_assoc g h k := by apply Aff1.ext <;> simp [mul_add, mul_assoc, add_assoc]
  inv_mul_cancel g := by apply Aff1.ext <;> simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance : MulAction (Aff1 F) F where
  smul g x := g.u*x+g.v
  one_smul x := by change (1:F)*x+0=x; simp
  mul_smul g h x := by
    change ((g.u*h.u:F)*x+(g.u*h.v+g.v))=g.u*(h.u*x+h.v)+g.v
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma slope_ne (g : Aff1 F) : g.slope ≠ 0 := g.u.ne_zero
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma slope_one : (1 : Aff1 F).slope = 1 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma slope_mul (g h : Aff1 F) : (g*h).slope = g.slope*h.slope := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma slope_inv (g : Aff1 F) : (g⁻¹).slope = g.slope⁻¹ := by simp [slope]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma tr_slope (x : F) : (tr x).slope = 1 := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma smul_def (g : Aff1 F) (x : F) : g • x = g.slope*x+g.v := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma tr_smul (x y : F) : tr x • y = y+x := by simp [smul_def,tr,slope]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma tr_zero : tr (0 : F) = 1 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tr_add (x y : F) : tr (x+y) = tr x * tr y := by
  change tr (x+y) = ⟨1*1,(1:F)*y+x⟩
  simp [tr,add_comm]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tr_neg (x : F) : tr (-x) = (tr x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one,← tr_add,neg_add_cancel,tr_zero]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tr_iff (g : Aff1 F) : tr g.v = g ↔ g.slope = 1 := by
  refine ⟨fun h => h ▸ ?_,fun h => Aff1.ext (Units.ext h.symm) rfl⟩
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma eq_of_image (hs : g.slope = h.slope) (hx : g • x = h • x) : g = h := by
  rw [smul_def,smul_def,hs] at hx
  exact Aff1.ext (Units.ext hs) (add_left_cancel hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma eq_of_two (he : x ≠ y) (hx : g • x = h • x) (hy : g • y = h • y) : g = h := by
  refine eq_of_image ?_ hx
  simp only [smul_def] at hx hy
  apply mul_right_cancel₀ (sub_ne_zero.mpr he)
  linear_combination hx - hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma conj_tr (g : Aff1 F) (x : F) : tr (g.slope*x) = g * tr x * g⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply eq_of_image (x:=0)
  · simp
  · simp [mul_smul,smul_def,slope,tr]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma commute_image (hk : g.slope ≠ 1) (hx : x ≠ -g.v/(g.slope-1))
    {a b : Aff1 F} (ha : g*a = a*g) (hb : g*b = b*g) (he : a • x = b • x) :
    a = b := by
  have hf : g • x ≠ x := fun h => hx ((eq_div_iff (sub_ne_zero.mpr hk)).mpr (by
    rw [smul_def] at h
    linear_combination h))
  apply eq_of_two hf _ he
  rw [← mul_smul,← mul_smul,← ha,← hb,mul_smul,mul_smul,he]

end Aff1

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Cluster.reverse {G : Type*} [Group G] [DecidableEq G] {H B : Finset G}
    {x y : G} {K : ℝ} {n : ℕ} (c : Cluster H B x K) (h : y ∈ H^n) : y⁻¹ ∈ H^n := by
  induction n generalizing y with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
    rw [pow_succ',mul_inv_rev]
    exact mul_mem_mul (c.symm _ hb) (ih ha)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def weight : ℕ → ℕ
  | 0 => 4
  | n + 1 => weight n * weight n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma weight_ge (n : ℕ) : 4 ≤ weight n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [weight]; nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Space {ι : Type*} (F : ι → Type*) := ∀ i, F i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Moves {ι : Type*} (F : ι → Type*) [∀ i, Field (F i)] := ∀ i, Aff1 (F i)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def slopes (g : Moves F) : Space F := fun i => (g i).slope
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def trans (x : Space F) : Moves F := fun i => Aff1.tr (x i)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def seeds (H : Finset (Moves F)) := insert 0 (insert 1 (H.image slopes))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma act_coord (g : Moves F) (x : Space F) (i : ι) : (g • x) i = (g i) • (x i) := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma trans_act (x y : Space F) : trans x • y = y + x := by
  ext i
  exact Aff1.tr_smul _ _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma trans_injective : Function.Injective (trans (F:=F)) := by
  intro x y h
  exact funext fun i => congrArg (fun g : Moves F => (g i).v) h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] lemma trans_zero : trans (0 : Space F) = 1 := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma trans_neg (x : Space F) : trans (-x) = (trans x)⁻¹ := funext fun _ => Aff1.tr_neg _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma trans_add (x y : Space F) : trans (x+y) = trans x * trans y := funext fun _ => Aff1.tr_add _ _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma trans_mul (g : Moves F) (x : Space F) : trans (slopes g*x) = g*trans x*g⁻¹ :=
  funext fun _ => Aff1.conj_tr _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Cluster.trans_power (c : Cluster H B z K) (hs : s ∈ pool (seeds H) n)
    (ht : trans t ∈ H^m) (hm : 1 ≤ m) : trans (s*t) ∈ H^(weight n*m) := by
  induction n generalizing s t m with
  | zero =>
    change s ∈ insert _ (insert _ _) at hs
    rcases mem_insert.mp hs with rfl | h
    · rw [zero_mul,trans_zero]
      exact one_mem_pow c.unit
    rcases mem_insert.mp h with rfl | h
    · rw [one_mul]
      exact pow_subset_pow_right c.unit (by simp [weight]; omega : m ≤ weight 0*m) ht
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    rw [trans_mul]
    apply pow_subset_pow_right c.unit (by simp [weight]; omega : 1+m+1 ≤ weight 0*m)
    rw [pow_add,pow_add,pow_one]
    exact mul_mem_mul (mul_mem_mul hg ht) (c.symm _ hg)
  | succ n ih =>
    have hw : 2*(weight n*m) ≤ weight (n+1)*m := by
      rw [weight,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := weight_ge n; omega))
    have hw' : weight n*m ≤ weight (n+1)*m := by omega
    simp only [pool.eq_2,mem_union] at hs
    rcases hs with h | h | h | h
    · exact pow_subset_pow_right c.unit hw' (ih h ht hm)
    · obtain ⟨s,hs,rfl⟩ := mem_neg.mp h
      rw [neg_mul,trans_neg]
      exact pow_subset_pow_right c.unit hw' (c.reverse (ih hs ht hm))
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp h
      rw [add_mul,trans_add]
      rw [two_mul] at hw
      apply pow_subset_pow_right c.unit hw
      rw [pow_add]
      exact mul_mem_mul (ih ha ht hm) (ih hb ht hm)
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp h
      rw [mul_assoc,weight,mul_assoc]
      exact ih ha (ih hb ht hm) (Nat.mul_pos (by have := weight_ge n; omega) hm)

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pot (H : Finset (Moves F)) (i : ι) := H.image fun g => (g i).slope
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Noncomm (H : Finset (Moves F)) (i : ι) :=
  ∃ g ∈ H, ∃ h ∈ H, g i*h i ≠ h i*g i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Active (H : Finset (Moves F)) (T : ℝ) (i : ι) : Prop :=
  T^2 < ((pot H i).card:ℝ) ∧ Noncomm H i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def extent (n m : ℕ) := weight (8*n+3+m+1)*4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def total (n m : ℕ) := 1 + extent n m * (m+1)

structure Control (H B : Finset (Moves F)) (z : Moves F) (K T : ℝ) (n : ℕ) : Prop where
  c : Cluster H B z K
  scale : 10 ≤ T
  limit : (B.card:ℝ) ≤ T^n
  size : ∀ k ≤ total n (Fintype.card ι), ((H^k).card:ℝ) ≤ B.card*T

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Control.commutator (w : Control H B z K T n) (hg : g ∈ H) (hh : h ∈ H) :
    ∃ t : Space F, trans t ∈ H^4 ∧ ∀ i, t i = 0 ↔ g i*h i = h i*g i := by
  let u := (g*h)*(h*g)⁻¹
  let t : Space F := fun i => (u i).v
  have ht : trans t = u := by
    ext i : 1
    apply ((u i).tr_iff).mpr
    simp only [u,Pi.mul_apply,Pi.inv_apply,Aff1.slope_mul,Aff1.slope_inv]
    rw [mul_comm (h i).slope,mul_inv_cancel₀
      (mul_ne_zero (g i).slope_ne (h i).slope_ne)]
  refine ⟨t,?_,fun i => ?_⟩
  · rw [ht,show 4 = 2 + 2 from rfl,pow_add,sq]
    exact mul_mem_mul (mul_mem_mul hg hh) (by
      rw [← sq]; exact w.c.reverse (by rw [sq]; exact mul_mem_mul hh hg))
  · have hi : Aff1.tr (t i) = (g i*h i)*(h i*g i)⁻¹ := congrFun ht i
    rw [← mul_inv_eq_one (a:=g i*h i),← hi]
    exact ⟨fun he => by rw [he,Aff1.tr_zero],fun he => congrArg Aff1.v he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Control.visible (w : Control H B z K T n) (h : Noncomm H i) :
    ∃ t : Space F, trans t ∈ H^4 ∧ t i ≠ 0 ∧ ∀ j, ¬Noncomm H j → t j = 0 := by
  obtain ⟨g,hg,k,hk,he⟩ := h
  obtain ⟨t,ht,hc⟩ := w.commutator hg hk
  exact ⟨t,ht,fun hz => he ((hc i).mp hz),fun j hj => (hc j).mpr
    (by_contra fun h => hj ⟨g,hg,k,hk,h⟩)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Control.power (w : Control H B z K T n) (hs : s ∈ pool (seeds H) m)
    (hm : m ≤ 8*n+3+Fintype.card ι+1) (ht : trans t ∈ H^4) :
    trans (s*t) ∈ H^(extent n (Fintype.card ι)) :=
  w.c.trans_power (pool_mono hm hs) ht (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Control.field (w : Control H B z K T n) (hi : Active H T i) :
    ∃ E : Subfield (F i), ∀ a, a ∈ E ↔ ∃ s ∈ pool (seeds H) (8*n), s i = a := by
  let A := (seeds H).image (Pi.evalRingHom F i)
  have h₀ : 0 ∈ A := mem_image.mpr ⟨0,mem_insert_self _ _,rfl⟩
  have h₁ : 1 ∈ A := mem_image.mpr ⟨1,mem_insert_of_mem (mem_insert_self _ _),rfl⟩
  have ha : T^2 < (A.card:ℝ) := by
    refine hi.1.trans_le (Nat.cast_le.mpr (card_le_card ?_))
    intro a h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨slopes g,mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem slopes hg)),rfl⟩
  let d := extent n (Fintype.card ι)
  have hd : d ≤ total n (Fintype.card ι) := by
    unfold total; rw [mul_add,mul_one]; unfold d; omega
  have hu : ((pool A (8*n)).card:ℝ) ≤ T^(n+1) := by
    obtain ⟨t,ht,ht',_⟩ := w.visible hi.2
    rw [pow_succ]
    have ht'' : 0 ≤ T := by linarith [w.scale]
    refine le_trans ?_ ((w.size d hd).trans (mul_le_mul_of_nonneg_right w.limit ht''))
    apply Nat.cast_le.mpr
    unfold A
    rw [← pool_image]
    refine card_le_card_of_surjOn (fun g : Moves F => (g i).v / t i) ?_
    intro a h
    obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact ⟨trans (s*t),w.power hs (by omega) ht,mul_div_cancel_right₀ _ ht'⟩
  obtain ⟨E,hE⟩ := field_depth w.scale h₀ h₁ ha n hu
  refine ⟨E,fun a => ?_⟩
  unfold A at hE
  rw [hE,← pool_image]
  exact mem_image

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def SplitAt (H : Finset (Moves F)) (n : ℕ) (i j : ι) : Prop :=
  ∃ s ∈ pool (seeds H) (8*n+3), s i ≠ 0 ∧ s j = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Control.cast_agree (w : Control H B z K T n) (hj : Active H T j)
    (h : ¬SplitAt H n i j) (k : ℕ) :
    ∀ s ∈ pool (seeds H) (8*n), s j = k → s i = k := by
  obtain ⟨E,hE⟩ := w.field hj
  have he : ∀ a ∈ pool (seeds H) (8*n+1), ∀ b ∈ pool (seeds H) (8*n+1),
      a j = b j → a i = b i := by
    intro a ha b hb hab
    by_contra hn
    exact h ⟨a-b,pool_sub ha hb,sub_ne_zero.mpr hn,sub_eq_zero.mpr hab⟩
  have h₁ : (1 : Space F) ∈ pool (seeds H) (8*n) :=
    pool_mem (mem_insert_of_mem (mem_insert_self _ _)) _
  induction k with
  | zero =>
    intro s hs hs'
    simp only [Nat.cast_zero] at *
    exact he _ (pool_succ _ _ hs) 0 (pool_mem (mem_insert_self _ _) _) hs'
  | succ k ih =>
    intro s hs hs'
    obtain ⟨t,ht,ht'⟩ := (hE k).mp (natCast_mem E _)
    have hh := he s (pool_succ _ _ hs) _ (pool_add ht h₁) (by
      rw [hs',Nat.cast_succ,Pi.add_apply,Pi.one_apply,ht'])
    rw [hh,Pi.add_apply,Pi.one_apply,ih t ht ht',Nat.cast_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Control.split_char (w : Control H B z K T n) (hj : Active H T j)
    (hp : ringChar (F i) ≠ ringChar (F j)) : SplitAt H n i j := by
  by_contra hn
  have hc := w.cast_agree hj hn (ringChar (F j)) 0 (pool_mem (mem_insert_self _ _) _)
    ((ringChar.spec _ _).mpr dvd_rfl).symm
  exact hp ((Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar _) (CharP.prime_ringChar _)).mp
    (ringChar.dvd hc.symm))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma split_small (hi : Active H T i) (hj : ((pot H j).card:ℝ) ≤ T^2) (n : ℕ) :
    SplitAt H n i j := by
  by_contra hn
  have hh : ∀ g ∈ H, ∀ h ∈ H, (g j).slope = (h j).slope → (g i).slope = (h i).slope := by
    intro g hg h hh he
    by_contra hc
    exact hn ⟨slopes g - slopes h,pool_sub
      (pool_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hg))) (8*n+1))
      (pool_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hh))) (8*n+1)),
      sub_ne_zero.mpr hc,sub_eq_zero.mpr he⟩
  have he : ∀ a ∈ pot H j, ∃ g ∈ H, (g j).slope = a := fun _ h => mem_image.mp h
  choose! g hg h' using he
  refine (not_le.mpr hi.1) (le_trans (Nat.cast_le.mpr
    (card_le_card_of_surjOn (fun a => (g a i).slope) ?_)) hj)
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  have ha : (u j).slope ∈ pot H j := mem_image_of_mem (fun g => (g j).slope) hu
  exact ⟨_,ha,hh _ (hg _ ha) _ hu (h' _ ha)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Separates (H : Finset (Moves F)) (T : ℝ) (n : ℕ) :=
  ∀ i, Active H T i → ∀ j, Active H T j → i ≠ j → SplitAt H n i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Control.distinct (w : Control H B z K T n)
    (hp : Function.Injective (fun i => ringChar (F i))) : Separates H T n :=
  fun _ _ _ hj he => w.split_char hj (hp.ne he)

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma isolate_factor (e : Separates H T n) (hi : Active H T i) (I : Finset ι) :
    ∃ s ∈ pool (seeds H) (8*n+3+I.card), s i ≠ 0 ∧
      ∀ j ∈ I, i ≠ j → Noncomm H j → s j = 0 := by
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨1,pool_mem (mem_insert_of_mem (mem_insert_self _ _)) _,one_ne_zero,
      fun j hj => False.elim (notMem_empty _ hj)⟩
  | @insert j I hj ih =>
    obtain ⟨s,hs,hs',he⟩ := ih
    rw [card_insert_of_notMem hj,← add_assoc]
    by_cases h : i ≠ j ∧ Noncomm H j
    · have ht : SplitAt H n i j := by
        rcases lt_or_ge (T^2) ((pot H j).card:ℝ) with ht | ht
        · exact e _ hi _ ⟨ht,h.2⟩ h.1
        · exact split_small hi ht _
      obtain ⟨t,ht,ht₁,ht₂⟩ := ht
      refine ⟨s*t,pool_mul hs (pool_mono (by omega) ht),mul_ne_zero hs' ht₁,?_⟩
      intro k hk hk' hc
      rw [Pi.mul_apply]
      rcases mem_insert.mp hk with rfl | hk
      · rw [ht₂,mul_zero]
      · rw [he _ hk hk' hc,zero_mul]
    · refine ⟨s,pool_succ _ _ hs,hs',?_⟩
      intro k hk hk' hc
      rcases mem_insert.mp hk with rfl | hk
      · exact False.elim (h ⟨hk',hc⟩)
      · exact he _ hk hk' hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Solo (i : ι) (t : Space F) := ∀ j, i ≠ j → t j = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def shifts (H : Finset (Moves F)) (k : ℕ) : Finset (Space F) :=
  univ.filter fun t => trans t ∈ H^k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mem_shifts : t ∈ shifts H k ↔ trans t ∈ H^k := by simp [shifts]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sectionAt (H : Finset (Moves F)) (k : ℕ) (i : ι) (b : Bool) :=
  (shifts H k).filter (fun t => b = true → Solo i t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Control.access (w : Control H B z K T n) (hi : Active H T i)
    (b : Bool) (e : b = true → Separates H T n) :
    ∃ (E : Subfield (F i)) (u : F i), u ≠ 0 ∧
      (∀ g ∈ H, (g i).slope ∈ E) ∧ (∀ a ∈ E, ∃ s ∈ pool (seeds H) (8*n), s i = a) ∧
      (∀ a ∈ E, ∃ t ∈ sectionAt H (extent n (Fintype.card ι)) i b, t i = a*u) := by
  obtain ⟨t,ht,ht',ht''⟩ := w.visible hi.2
  obtain ⟨E,hE⟩ := w.field hi
  obtain ⟨v,hv,hv',hv''⟩ : ∃ v ∈ pool (seeds H) (8*n+3+Fintype.card ι),
      v i ≠ 0 ∧ (b = true → Solo i (v*t)) := by
    by_cases hb : b = true
    · obtain ⟨v,hv,hv',hv''⟩ := isolate_factor (e hb) hi univ
      rw [card_univ] at hv
      refine ⟨v,hv,hv',fun _ j hj => ?_⟩
      rw [Pi.mul_apply]
      by_cases hc : Noncomm H j
      · rw [hv'' _ (mem_univ _) hj hc,zero_mul]
      · rw [ht'' _ hc,mul_zero]
    · exact ⟨1,pool_mem (mem_insert_of_mem (mem_insert_self _ _)) _,one_ne_zero,
        fun h => (hb h).elim⟩
  refine ⟨E,(v*t) i,mul_ne_zero hv' ht',?_,fun a => (hE a).mp,?_⟩
  · intro g hg
    exact (hE _).mpr ⟨slopes g,pool_mem
      (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hg))) _,rfl⟩
  · intro a ha
    obtain ⟨s,hs,rfl⟩ := (hE a).mp ha
    refine ⟨s*(v*t),mem_filter.mpr ⟨mem_shifts.mpr ?_,?_⟩,rfl⟩
    · rw [← mul_assoc]
      exact w.power (pool_mul (pool_mono (by omega) hs) hv) le_rfl ht
    · intro hb j hj
      rw [Pi.mul_apply,hv'' hb j hj,mul_zero]

end Erdos89.Symmetry

end
end


/- FullDirection -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inject_sum {α β : Type*} [DecidableEq β] {A : Finset α} {B : Finset β}
    (e : α → β) (he : Set.MapsTo e ↑A ↑B) (hi : Set.InjOn e ↑A) (f : β → ℝ)
    (h : ∀ x, 0 ≤ f x) : ∑ x ∈ A, f (e x) ≤ ∑ x ∈ B, f x := by
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr he) (fun _ _ _ => h _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Control.average (w : Control H B z K T n)
    (hk : 1+k ≤ total n (Fintype.card ι)) (hD : ∀ t ∈ D, trans t ∈ H^k)
    (p : Moves F → ℝ) (hp : ∀ g, 0 ≤ p g) (hm : 0 ≤ M)
    (hs : ∀ g, ∑ t ∈ D, p (g * (trans t)⁻¹) ≤ M) :
    D.card * (∑ g ∈ B, p g) ≤ B.card * T * M := by
  have hh (t) (ht : t ∈ D) : (∑ g ∈ B, p g) ≤ ∑ u ∈ H^(1+k), p (z*u*(trans t)⁻¹) := by
    have he : Set.MapsTo (fun g => z⁻¹*g*trans t) ↑B ↑(H^(1+k)) := by
      intro g hg
      rw [pow_add,pow_one]
      exact mul_mem_mul (w.c.sub g hg) (hD t ht)
    have hi : Function.Injective (fun g => z⁻¹*g*trans t) :=
      fun _ _ h => mul_left_cancel (mul_right_cancel h)
    have h := inject_sum _ he hi.injOn (fun u => p (z*u*(trans t)⁻¹)) (fun _ => hp _)
    simp only [← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] at h
    exact h
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum hh).trans ?_
  rw [sum_comm]
  have hc := sum_le_card_nsmul (H^(1+k))
    (fun g => ∑ t ∈ D, p (z*g*(trans t)⁻¹)) M (fun _ _ => hs _)
  rw [nsmul_eq_mul] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (w.size _ hk) hm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def absCorr (b a : Space F → ℝ) (g : Moves F) := corr (fun x => |b x|) (fun x => |a x|) g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma absCorr_nn (b a : Space F → ℝ) (g : Moves F) : 0 ≤ absCorr b a g :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma le_absCorr (b a : Space F → ℝ) (g : Moves F) : |corr b a g| ≤ absCorr b a g := by
  unfold corr
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => (abs_mul _ _).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sum_absCorr (b a : Space F → ℝ) (g : Moves F)
    (hs : ∀ x, ∑ t ∈ D, |a (x+t)| ≤ M) :
    ∑ t ∈ D, absCorr b a (g * (trans t)⁻¹) ≤ M * mass b := by
  have he (t : Space F) : absCorr b a (g * (trans t)⁻¹) =
      ∑ x, |a (g⁻¹ • x + t)| * |b x| := by
    unfold absCorr
    rw [← corr_inv]
    simp only [mul_inv_rev, inv_inv, corr, mul_smul, trans_act]
  simp_rw [he]
  rw [sum_comm]
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hs _) (abs_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Control.shift_count (w : Control H B z K T n)
    (hk : 1+k ≤ total n (Fintype.card ι)) (hD : ∀ t ∈ D, trans t ∈ H^k)
    (hs : ∀ x, ∑ t ∈ D, |f (x+t)| ≤ M) (hm : 0 ≤ M)
    (hf : mass f ≤ r*T) (hr : 0 < r) (hb : B ⊆ rich (Moves F) f r T)
    (hp : 0 < (B.card:ℝ)) :
    (D.card:ℝ) ≤ T^3*M := by
  have ht : 0 < T := by linarith [w.scale]
  have h := w.average hk hD (absCorr f f) (absCorr_nn _ _) (M:=M*(r*T))
    (by positivity) (fun g => (sum_absCorr f f g hs).trans
      (mul_le_mul_of_nonneg_left hf hm))
  have h' : B.card * (r/T) ≤ ∑ g ∈ B, absCorr f f g := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun g hg => (mem_rich.mp (hb hg)).trans
      ((le_abs_self _).trans (le_absCorr _ _ _))
  apply le_of_mul_le_mul_right _ (show 0 < (B.card:ℝ)*(r/T) by positivity)
  refine (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)).trans (h.trans ?_)
  apply le_of_eq
  field_simp

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {U V : Finset F} {x y a b : F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def base (F : Type*) [Field F] [Fintype F] := univ.filter (fun x : F => x ∈ (⊥ : Subfield F))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma in_base : x ∈ base F ↔ x ∈ (⊥ : Subfield F) := by simp [base]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma base_card (F : Type*) [Field F] [Fintype F] : (base F).card = ringChar F := by
  let : Fact (Nat.Prime (ringChar F)) := ⟨CharP.prime_ringChar _⟩
  have he : (↥(base F)) ≃ (⊥ : Subfield F) :=
    Equiv.subtypeEquiv (Equiv.refl F) (fun _ => in_base)
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card,Nat.card_congr he]
  exact Subfield.card_bot F _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma base_nat (hx : x ∈ (⊥ : Subfield F)) : ∃ k : ℕ, (k : F) = x := by
  let p := ringChar F
  let : Fact (Nat.Prime p) := ⟨CharP.prime_ringChar _⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  rw [Subfield.bot_eq_of_zMod_algebra p] at hx
  obtain ⟨a,rfl⟩ := hx
  exact ⟨a.val,by rw [← map_natCast (algebraMap (ZMod p) F),ZMod.natCast_zmod_val]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma subfield_square {E : Subfield F} (hx : x ∈ E) (hne : x ∉ (⊥ : Subfield F))
    (h : ∀ y ∈ E, y ∈ V) : (ringChar F)^2 ≤ V.card := by
  rw [← base_card,sq,← card_product]
  let P := (⊥ : Subfield F)
  have he : ∀ a ∈ base F, a ∈ E := fun _ ha => (show P ≤ E from bot_le) (in_base.mp ha)
  refine card_le_card_of_injOn (mix x) ?_ ?_
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact h _ (E.add_mem (he _ ha) (E.mul_mem hx (he _ hb)))
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq hm
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hc,hd⟩ := mem_product.mp hq
    change a + x*b = c + x*d at hm
    by_cases he' : b = d
    · rw [he'] at hm
      exact Prod.ext (add_right_cancel hm) he'
    · have hh : x = (c-a)/(b-d) := (eq_div_iff (sub_ne_zero.mpr he')).mpr
        (by linear_combination hm)
      apply False.elim
      apply hne
      rw [hh]
      exact P.div_mem (P.sub_mem (in_base.mp hc) (in_base.mp ha))
        (P.sub_mem (in_base.mp hb) (in_base.mp hd))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def line (x : F) := (base F).image fun a => a*x
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Ray (U : Finset F) := ∃ x : F, x ≠ 0 ∧ U = line x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mem_line : a ∈ line x ↔ ∃ c ∈ (⊥ : Subfield F), c*x = a := by
  simp only [line,mem_image,in_base]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ray.card (h : Ray U) : U.card = ringChar F := by
  obtain ⟨x,hx,rfl⟩ := h
  exact (card_image_of_injOn (mul_left_injective₀ hx).injOn).trans (base_card _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ray.zero (h : Ray U) : 0 ∈ U := by
  obtain ⟨x,_,rfl⟩ := h
  exact mem_line.mpr ⟨0,zero_mem _,zero_mul _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ray.sub (h : Ray U) (hx : x ∈ U) (hy : y ∈ U) : x-y ∈ U := by
  obtain ⟨t,_,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := mem_line.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_line.mp hy
  exact mem_line.mpr ⟨a-b,sub_mem ha hb,sub_mul _ _ _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ray.mul (h : Ray U) (ha : a ∈ (⊥ : Subfield F)) (hx : x ∈ U) : a*x ∈ U := by
  obtain ⟨t,_,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := mem_line.mp hx
  exact mem_line.mpr ⟨_,mul_mem ha hb,mul_assoc _ _ _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ray.det (h : Ray U) (hx : x ∈ U) (hx' : x ≠ 0)
    (hy : y ∈ U) : y/x ∈ (⊥ : Subfield F) := by
  obtain ⟨t,ht,rfl⟩ := h
  obtain ⟨a,ha,rfl⟩ := mem_line.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_line.mp hy
  rw [mul_div_mul_right _ _ ht]
  exact Subfield.div_mem _ hb ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ray.unique (hu : Ray U) (hv : Ray V) (hx : x ∈ U) (hy : x ∈ V) (hn : x ≠ 0) : U = V := by
  refine eq_of_subset_of_card_le ?_ (by rw [hu.card,hv.card])
  intro y h
  simpa only [div_mul_cancel₀ _ hn] using hv.mul (hu.det hx hn h) hy

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def SliceBound (f : Space F → ℝ) (i : ι) (M : ℝ) :=
  ∀ x, ∑ y : F i, |f (x + Pi.single i y)| ≤ M

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Solo.single (h : Solo i t) : Pi.single i (t i) = t := by
  ext j
  by_cases hj : j = i
  · subst j; rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hj,h _ (Ne.symm hj)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma SliceBound.sum (h : SliceBound f i M)
    (hD : ∀ t ∈ D, Solo i t) (x : Space F) : ∑ t ∈ D, |f (x+t)| ≤ M := by
  refine le_trans ?_ (h x)
  have hi : Set.InjOn (fun t : Space F => t i) ↑D := by
    intro u hu v hv he
    exact (hD u hu).single.symm.trans ((congrArg (Pi.single i) he).trans (hD v hv).single)
  have hh := inject_sum _ (fun _ _ => mem_univ _) hi
    (fun y => |f (x+Pi.single i y)|) (fun _ => abs_nonneg _)
  refine le_trans (le_of_eq ?_) hh
  exact sum_congr rfl fun t ht => by rw [(hD t ht).single]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma total_ge (n m : ℕ) : 1 + extent n m ≤ total n m := by
  unfold total
  rw [mul_add,mul_one]; omega

structure Strong (H B : Finset (Moves F)) (z : Moves F) (K T : ℝ) (n : ℕ)
    (f : Space F → ℝ) (r : ℝ) : Prop extends Control H B z K T n where
  richB : B ⊆ rich (Moves F) f r T
  pos : 0 < r
  many : 0 < (B.card:ℝ)
  weightBound : mass f ≤ r*T

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Strong.section_count (w : Strong H B z K T n f r) (i : ι) (b : Bool)
    (hm : 0 ≤ M) (hs : b = true → SliceBound f i M) (ha : b = false → mass f ≤ M) :
    ((sectionAt H (extent n (Fintype.card ι)) i b).card:ℝ) ≤ T^3*M := by
  refine w.toControl.shift_count (total_ge _ _) (fun t ht =>
    mem_shifts.mp (mem_filter.mp ht).1) ?_ hm w.weightBound w.pos w.richB w.many
  intro x
  by_cases h : b = false
  · refine le_trans ?_ (ha h)
    exact inject_sum (fun t => x+t) (fun _ _ => mem_univ _)
      (add_right_injective x).injOn (fun u => |f u|) (fun _ => abs_nonneg _)
  · have h' : b = true := by simp_all only [Bool.not_eq_false]
    exact (hs h').sum (D:=sectionAt H (extent n (Fintype.card ι)) i b) (fun t ht => (mem_filter.mp ht).2 h') x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Strong.prime_slopes (w : Strong H B z K T n f r) (hi : Active H T i)
    (b : Bool) (e : b = true → Separates H T n)
    (hu : ((sectionAt H (extent n (Fintype.card ι)) i b).card:ℝ) < (ringChar (F i):ℝ)^2)
    (hg : g ∈ H) : (g i).slope ∈ (⊥ : Subfield (F i)) := by
  obtain ⟨E,v,hv,hh,_,ha⟩ := w.toControl.access hi b e
  by_contra hn
  let D := sectionAt H (extent n (Fintype.card ι)) i b
  have hs : ∀ a ∈ E, a ∈ D.image (fun t => t i / v) := by
    intro a h
    obtain ⟨t,ht,ht'⟩ := ha a h
    exact mem_image.mpr ⟨t,ht,by rw [ht',mul_div_cancel_right₀ _ hv]⟩
  have h := (subfield_square (hh _ hg) hn hs).trans card_image_le
  exact (not_le.mpr hu) (by exact_mod_cast h)

structure Direction (H : Finset (Moves F)) (n : ℕ) (i : ι) (V : Finset (F i)) : Prop where
  line : Ray V
  move : ∀ y ∈ V, trans (Pi.single i y : Space F) ∈ H^(extent n (Fintype.card ι))
  prime : ∀ g ∈ H, (g i).slope ∈ (⊥ : Subfield (F i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Strong.direction (w : Strong H B z K T n f r) (hi : Active H T i)
    (e : Separates H T n) (hm : 0 ≤ M) (hs : SliceBound f i M)
    (hp : T^3*M < (ringChar (F i):ℝ)^2) :
    ∃ V, Direction H n i V := by
  obtain ⟨E,v,hv,_,_,ha⟩ := w.toControl.access hi true (fun _ => e)
  have hu := (w.section_count i true hm (fun _ => hs) (by simp)).trans_lt hp
  refine ⟨line v,⟨v,hv,rfl⟩,?_,fun _ => w.prime_slopes hi true (fun _ => e) hu⟩
  intro y hy
  obtain ⟨c,hc,rfl⟩ := mem_line.mp hy
  obtain ⟨t,ht,ht'⟩ := ha c ((show (⊥ : Subfield (F i)) ≤ E from bot_le) hc)
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  rw [← ht',(he rfl).single]
  exact mem_shifts.mp ht

end Erdos89.Symmetry

end
end


/- RayActions -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Twin (F : Type*) := fun _ : Bool => F

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {B H S : Finset (Moves (Twin F))} {g h z : Moves (Twin F)} {f : Space (Twin F) → ℝ}
    {r T L K : ℝ} {n : ℕ} {i j : Bool}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Reciprocal (g : Moves (Twin F)) := (g false).slope * (g true).slope = 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def reciprocal (F : Type*) [Field F] : Subgroup (Moves (Twin F)) where
  carrier := {g | Reciprocal g}
  mul_mem' := by
    intro x y hx hy
    change Reciprocal x at hx
    change Reciprocal y at hy
    change Reciprocal (x*y)
    simp only [Reciprocal,Pi.mul_apply,Aff1.slope_mul]
    rw [mul_mul_mul_comm,hx,hy,mul_one]
  one_mem' := by change Reciprocal 1; simp [Reciprocal]
  inv_mem' := by
    intro x hx
    change Reciprocal x at hx
    change Reciprocal x⁻¹
    simp only [Reciprocal,Pi.inv_apply,Aff1.slope_inv]
    rw [← mul_inv,hx,inv_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Reciprocal.pair (hg : Reciprocal g) (he : i ≠ j) :
    (g i).slope * (g j).slope = 1 := by
  cases i <;> cases j <;> first | contradiction | exact hg | exact (mul_comm _ _).trans hg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Strong.reciprocal_separates (w : Strong H B z K T n f r)
    (h : ∀ g ∈ H, Reciprocal g) (hr : T^3 * (r*T) < (ringChar F:ℝ)^2) :
    Separates H T n := by
  intro i hi j hj he
  by_contra hn
  have ht : 10 ≤ T := w.scale
  have h₁ : 0 ≤ T := by linarith
  have hu := (w.section_count j false (mul_nonneg w.pos.le h₁) (by simp)
    (fun _ => w.weightBound)).trans_lt hr
  have hp : pot H i ⊆ {1,-1} := by
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    have e := w.prime_slopes hj false (by simp) hu hg
    obtain ⟨k,hk⟩ := base_nat e
    have ha := w.toControl.cast_agree hj hn k (slopes g)
      (pool_mem (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem slopes hg))) _) hk.symm
    have hh : (g i).slope = (g j).slope := ha.trans hk
    simp only [mem_insert,mem_singleton,← mul_self_eq_one_iff]
    exact (congrArg (fun x => (g i).slope*x) hh).trans ((h g hg).pair he)
  have hh : ((pot H i).card:ℝ) ≤ 2 := by
    have he' := (card_le_card hp).trans (card_insert_le _ _)
    rw [card_singleton] at he'
    exact_mod_cast he'
  nlinarith [hi.1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Strong.reciprocal_inactive (w : Strong H B z K T n f r)
    (h : ∀ g ∈ H, Reciprocal g) (hr : T^3 * (r*T) < (ringChar F:ℝ)^2)
    (hp : T^4 < (ringChar F:ℝ)) (hs : ∀ i, SliceBound f i T) (i : Bool) :
    ¬Active H T i := by
  intro hi
  have ht := w.scale
  have h₁ : 0 ≤ T := by linarith
  have he := w.reciprocal_separates h hr
  have hm : T^3*T < (ringChar F:ℝ)^2 := by
    rw [← pow_succ]
    exact hp.trans_le (le_self_pow₀ (by nlinarith [ten_pow ht (by decide : 4 ≠ 0)]) (by decide))
  obtain ⟨V,hv⟩ := w.direction hi he h₁ (hs i) hm
  have hu := w.section_count i true h₁ (fun _ => hs i) (by simp)
  rw [← pow_succ] at hu
  refine (not_le.mpr hp) (le_trans ?_ hu)
  rw [← hv.line.card]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (Pi.single i) ?_ (Pi.single_injective i).injOn
  intro y hy
  exact mem_filter.mpr ⟨mem_shifts.mpr (hv.move _ hy),fun _ _ hj => Pi.single_eq_of_ne hj.symm _⟩

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Different (x y : Space F) := ∀ i, x i ≠ y i

structure Thin (f : Space F → ℝ) (r L : ℝ) : Prop where
  large : 10 ≤ L
  dim : (Fintype.card ι:ℝ) ≤ L
  pos : 0 < r
  total : mass f ≤ r*L
  bound : ∀ x, |f x| ≤ L
  marginal : ∀ i c, ∑ x with x i = c, |f x| ≤ r/L^8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Thin.positive (h : Thin f r L) : 0 < L := by linarith [h.large]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Thin.omit (h : Thin f r L) (g : Moves F) (a : Space F → ℝ)
    (ha : ∀ x, |a x| ≤ L) (x : Space F) :
    ∑ y with ¬Different y x, |a (g • y)| * |f y| ≤ r/L^6 := by
  have hr := h.pos
  have hl := h.positive
  let p := fun i (y : Space F) => y i = x i
  let w := fun y => |a (g • y)| * |f y|
  have hh : ∑ y with ¬Different y x, w y ≤ ∑ i, ∑ y with p i y, w y := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    have hn (i) : 0 ≤ if p i y then w y else 0 := by unfold w; split <;> positivity
    by_cases he : ¬Different y x
    · rw [if_pos he]
      simp only [Different, not_forall, ne_eq, not_not] at he
      obtain ⟨i,hi⟩ := he
      exact le_trans (le_of_eq (if_pos (show p i y from hi)).symm)
        (single_le_sum (fun i _ => hn i) (mem_univ i))
    · rw [if_neg he]
      exact sum_nonneg (fun i _ => hn i)
  apply hh.trans
  have hp (i) : ∑ y with p i y, w y ≤ L * (r/L^8) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.marginal i (x i)) hl.le)
    rw [mul_sum]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (ha _) (abs_nonneg _)
  refine (sum_le_sum (fun i _ => hp i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  refine le_trans (mul_le_mul_of_nonneg_right h.dim (by positivity)) ?_
  apply le_of_eq; field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def wt (f : Space F → ℝ) (g : Moves F) (x : Space F) := |f (g • x)| * |f x|

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma wt_nn (f : Space F → ℝ) (g : Moves F) (x : Space F) : 0 ≤ wt f g x :=
  mul_nonneg (abs_nonneg _) (abs_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Thin.matches (h : Thin f r L) (hg : r/L ≤ corr f f g) (x : Space F) :
    r/L^2 ≤ ∑ y with Different y x, wt f g y := by
  have hr := h.pos
  have hl := h.positive
  have hw : r/L ≤ ∑ y, wt f g y := hg.trans ((le_abs_self _).trans (le_absCorr _ _ _))
  rw [← sum_filter_add_sum_filter_not _ (fun y => Different y x)] at hw
  have h' : ∑ y with ¬Different y x, wt f g y ≤ r/L^6 := h.omit _ f h.bound x
  have he : r/L^2 + r/L^6 ≤ r/L := by
    field_simp
    have hp : L^4 ≤ L^5 := pow_le_pow_right₀ (by linarith [h.large]) (by decide)
    have hq : 1 ≤ L^4 := one_le_pow₀ (by linarith [h.large])
    nlinarith [mul_le_mul_of_nonneg_right h.large (show 0 ≤ L^4 by positivity)]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Thin.twins (h : Thin f r L) (hg : r/L ≤ corr f f g) :
    (r/L^2)^2 ≤ ∑ x, ∑ y with Different y x, wt f g x * wt f g y := by
  have hr := h.pos
  have hl := h.positive
  have hw : r/L^2 ≤ ∑ y, wt f g y := (div_le_div_of_nonneg_left hr.le hl
    (le_self_pow₀ (by linarith [h.large]) (by decide))).trans (hg.trans
    ((le_abs_self _).trans (le_absCorr _ _ _)))
  rw [sq]
  refine le_trans (mul_le_mul_of_nonneg_right hw (by positivity)) ?_
  rw [sum_mul]
  exact sum_le_sum fun x _ => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.matches hg _) (wt_nn _ _ _)

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pair_images (f : Space F → ℝ) (S : Finset (Moves F)) (he : Different y x) :
    ∑ g ∈ S, wt f g x * wt f g y ≤ |f x| * |f y| * mass f ^ 2 := by
  let w := fun p : Space F × Space F => |f p.1| * |f p.2|
  have hi : Function.Injective (fun g : Moves F => (g • x,g • y)) := by
    intro g h he'
    obtain ⟨ha,hb⟩ := Prod.mk.inj he'
    exact funext fun i => Aff1.eq_of_two (he i) (congrFun hb i) (congrFun ha i)
  have hm : mass f ^ 2 = ∑ p ∈ (univ : Finset (Space F)) ×ˢ univ, w p := by
    rw [sum_product,sq]
    simp only [mass,w,sum_mul,mul_sum]
    rw [sum_comm]
  rw [hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (inject_sum (A:=S) (B:=univ ×ˢ univ) _ (fun _ _ => mem_product.mpr ⟨mem_univ _,mem_univ _⟩) hi.injOn w
      (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) (by positivity))
  rw [mul_sum]
  apply le_of_eq
  exact sum_congr rfl fun g _ => by simp only [wt,w]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma twin_total (f : Space F → ℝ) (S : Finset (Moves F)) :
    ∑ g ∈ S, ∑ x, ∑ y with Different y x, wt f g x * wt f g y ≤ mass f ^ 4 := by
  rw [sum_comm]
  have hm : mass f ^ 4 = ∑ x, ∑ y, |f x| * |f y| * mass f ^ 2 := by
    simp_rw [← sum_mul,← mul_sum,← sum_mul]
    unfold mass
    ring
  rw [hm]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm]
  exact (sum_le_sum (fun y h => pair_images f S (x:=x) (y:=y) (mem_filter.mp h).2)).trans
    (sum_le_univ_sum_of_nonneg fun y => by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Thin.rich_upper (h : Thin f r L) (hz : Z ≤ L) (hz' : 0 < Z) :
    ((rich (Moves F) f r Z).card:ℝ) ≤ r^2 * L^10 := by
  have hr := h.pos
  have hl := h.positive
  let S := rich (Moves F) f r Z
  have he : S.card * (r/L^2)^2 ≤ mass f ^ 4 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact le_trans (sum_le_sum fun g hg => h.twins (g:=g) ((div_le_div_of_nonneg_left hr.le
      hz' hz).trans (mem_rich.mp hg))) (twin_total _ _)
  apply le_of_mul_le_mul_right _ (show 0 < (r/L^2)^2 by positivity)
  refine he.trans ?_
  calc
    _ ≤ (r*L)^4 := by
      have h₀ : 0 ≤ mass f := sum_nonneg fun _ _ => abs_nonneg _
      gcongr
      exact h.total
    _ = r^2 * L^8 * (r/L^2)^2 := by field_simp
    _ ≤ _ := by gcongr <;> linarith [h.large]

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def projected (H : Finset (Moves F)) (i : ι) := H.image fun g => g i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Few (H : Finset (Moves F)) (i : ι) (T : ℝ) (c : F i) :=
  ∀ a, a ≠ c → ∀ b, (((projected H i).filter (fun g => g • a = b)).card:ℝ) ≤ T^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inactive_few (hi : ¬Active H T i) (ht : 10 ≤ T) :
    ∃ c, Few H i T c := by
  by_cases hp : ((pot H i).card:ℝ) ≤ T^2
  · refine ⟨0,fun a _ b => le_trans (Nat.cast_le.mpr
      (card_le_card_of_injOn Aff1.slope ?_ ?_)) hp⟩
    · intro g hg
      obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_filter.mp hg).1
      exact mem_image_of_mem (fun k => (k i).slope) hk
    · intro g hg h hh he
      exact Aff1.eq_of_image he ((mem_filter.mp hg).2.trans (mem_filter.mp hh).2.symm)
  have hc : ∀ g ∈ projected H i, ∀ h ∈ projected H i, g*h = h*g := by
    intro g hg h hh
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hg
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hh
    exact by_contra fun h => hi ⟨lt_of_not_ge hp,l,hl,k,hk,h⟩
  obtain ⟨g,hg,he⟩ : ∃ g ∈ projected H i, g.slope ≠ 1 := by
    by_contra! h
    have ha : pot H i ⊆ {1} := by
      intro a ha
      obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
      exact mem_singleton.mpr (h _ (mem_image_of_mem (fun g => g i) hg))
    have h₁ := card_le_card ha
    rw [card_singleton] at h₁
    exact hp (le_trans (Nat.cast_le_one.mpr h₁) (by nlinarith))
  refine ⟨-g.v/(g.slope-1),fun a ha b => le_trans (Nat.cast_le_one.mpr
    (card_le_one.mpr ?_)) (by nlinarith)⟩
  intro x hx y hy
  exact Aff1.commute_image he ha (hc _ hg _ (mem_filter.mp hx).1)
    (hc _ hg _ (mem_filter.mp hy).1) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

structure Bands (H : Finset (Moves F)) (I : Finset ι) (V : ∀ i, Finset (F i))
    (c : Space F) (T : ℝ) (n : ℕ) : Prop where
  large : 10 ≤ T
  unit : 1 ∈ H
  on : ∀ i ∈ I, Direction H n i (V i)
  off : ∀ i ∉ I, V i = {0} ∧ Few H i T (c i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Framed (H : Finset (Moves F)) (T : ℝ) (n : ℕ) :=
  ∃ I V c, Bands H I V c T n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Strong.frame (w : Strong H B z K T n f r)
    (hd : ∀ i, Active H T i → ∃ V, Direction H n i V) : Framed H T n := by
  let I := univ.filter (Active H T)
  have he (i) : ∃ (V : Finset (F i)) (c : F i), (i ∈ I → Direction H n i V) ∧
      (i ∉ I → V = {0} ∧ Few H i T c) := by
    by_cases hi : Active H T i
    · obtain ⟨V,hV⟩ := hd i hi
      exact ⟨V,0,fun _ => hV,fun h => (h (mem_filter.mpr ⟨mem_univ _,hi⟩)).elim⟩
    · obtain ⟨c,hc⟩ := inactive_few hi w.scale
      exact ⟨{0},c,fun h => (hi (mem_filter.mp h).2).elim,fun _ => ⟨rfl,hc⟩⟩
  choose V c hV hc using he
  exact ⟨I,V,c,w.scale,w.c.unit,hV,hc⟩

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def blockSet (V : ∀ i, Finset (F i)) := Fintype.piFinset V
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cell (V : ∀ i, Finset (F i)) (x : Space F) := (blockSet V).image fun t => x+t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cells (V : ∀ i, Finset (F i)) := univ.image (cell V)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def vol (V : ∀ i, Finset (F i)) : ℝ := (blockSet V).card
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def GoodInput (c : Space F) (I : Finset ι) (x : Space F) := ∀ i ∉ I, x i ≠ c i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mem_block : t ∈ blockSet V ↔ ∀ i, t i ∈ V i := Fintype.mem_piFinset
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mem_cell : y ∈ cell V x ↔ y-x ∈ blockSet V := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    rwa [add_sub_cancel_left]
  · intro h
    exact mem_image.mpr ⟨_,h,by abel⟩

namespace Bands
variable (d : Bands H I V c T n)
include d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma zero (i) : 0 ∈ V i := by
  by_cases hi : i ∈ I
  · exact (d.on _ hi).line.zero
  · rw [(d.off _ hi).1]; exact mem_singleton_self _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sub (i) {x y : F i} (hx : x ∈ V i) (hy : y ∈ V i) : x-y ∈ V i := by
  by_cases hi : i ∈ I
  · exact (d.on _ hi).line.sub hx hy
  · simp [(d.off _ hi).1] at hx hy ⊢
    rw [hx,hy,sub_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma block_zero : (0 : Space F) ∈ blockSet V := mem_block.mpr d.zero
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma vol_pos : 0 < vol V := Nat.cast_pos.mpr (card_pos.mpr ⟨_,d.block_zero⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sub_mem (hx : x ∈ blockSet V) (hy : y ∈ blockSet V) : x-y ∈ blockSet V :=
  mem_block.mpr fun i => d.sub i (mem_block.mp hx _) (mem_block.mp hy _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma add_mem (hx : x ∈ blockSet V) (hy : y ∈ blockSet V) : x+y ∈ blockSet V := by
  simpa using d.sub_mem hx (d.sub_mem d.block_zero hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma own (x : Space F) : x ∈ cell V x := mem_cell.mpr (by rw [sub_self]; exact d.block_zero)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma cell_eq (h : y ∈ cell V x) : cell V y = cell V x := by
  ext z
  rw [mem_cell,mem_cell]
  exact ⟨fun h' => by simpa using d.add_mem h' (mem_cell.mp h),fun h' => by
    have ht := d.sub_mem h' (mem_cell.mp h)
    rwa [show z-x-(y-x) = z-y by abel] at ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma within (hX : X ∈ cells V) : x ∈ X ↔ cell V x = X := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp hX
  exact ⟨d.cell_eq,fun h => h ▸ d.own x⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma parallel (hX : X ∈ cells V) (hx : x ∈ X) (hy : y ∈ X) : x-y ∈ blockSet V :=
  mem_cell.mp (by rw [(d.within hX).mp hy]; exact hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma same_off (hX : X ∈ cells V) (hx : x ∈ X) (hy : y ∈ X) (hi : i ∉ I) : x i = y i := by
  have he := mem_block.mp (d.parallel hX hx hy) i
  rwa [(d.off _ hi).1,mem_singleton,Pi.sub_apply,sub_eq_zero] at he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma split_sum (f : Space F → ℝ) : (∑ X ∈ cells V, ∑ x ∈ X, f x) = ∑ x, f x := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s:=univ) (t:=cells V) (g:=cell V)
    (fun x hx => mem_image_of_mem _ hx) f)
  refine sum_congr rfl fun X hX => ?_
  nth_rw 1 [show X = univ.filter (fun x => cell V x = X) from Finset.ext fun x => by
    simp only [mem_filter,mem_univ,true_and,d.within hX]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma block_axis {a : F i} (hv : a ∈ V i) : (Pi.single i a : Space F) ∈ blockSet V := by
  apply mem_block.mpr
  intro j
  by_cases h : j = i
  · subst j; rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]; exact d.zero _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma move_axis {a : F i} (hv : a ∈ V i) :
    trans (Pi.single i a : Space F) ∈ H^(extent n (Fintype.card ι)) := by
  by_cases hi : i ∈ I
  · exact (d.on _ hi).move _ hv
  · rw [(d.off i hi).1,mem_singleton] at hv
    rw [hv,Pi.single_zero,trans_zero]
    exact one_mem_pow d.unit

end Bands

end Erdos89.Symmetry

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Symmetry
open Spatial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {B H S : Finset (Moves F)} {g h z : Moves F} {s t x y : Space F}
    {i j : ι} {r T L K M : ℝ} {m n k : ℕ}

variable {D : Finset (Space F)} {a b f : Space F → ℝ} {W Z : ℝ}

variable {I J : Finset ι} {V : ∀ i, Finset (F i)} {c : Space F} {X Y : Finset (Space F)}

namespace Bands
variable (d : Bands H I V c T n)
include d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma block_move (ht : t ∈ blockSet V) :
    trans t ∈ H^(extent n (Fintype.card ι)*Fintype.card ι) := by
  let a := extent n (Fintype.card ι)
  have h (J : Finset ι) :
      trans (∑ i ∈ J, Pi.single i (t i)) ∈ H^(a*J.card) := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,mul_add,mul_one,add_comm (a*J.card) a,
        pow_add,trans_add]
      exact mul_mem_mul (d.move_axis (mem_block.mp ht i)) ih
  simpa [a,univ_sum_single] using h univ

omit d in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma product_limit (n : ℕ) (ι : Type*) [Fintype ι] :
    1 + extent n (Fintype.card ι)*Fintype.card ι ≤ total n (Fintype.card ι) := by
  unfold total
  rw [mul_add]; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma act_parallel (hg : g ∈ H) (hX : X ∈ cells V) (hx : x ∈ X) (hy : y ∈ X) :
    g • x - g • y ∈ blockSet V := by
  refine mem_block.mpr fun i => ?_
  have he := mem_block.mp (d.parallel hX hx hy) i
  rw [Pi.sub_apply] at he
  rw [Pi.sub_apply,act_coord,act_coord,Aff1.smul_def,Aff1.smul_def, add_sub_add_right_eq_sub,← mul_sub]
  by_cases hi : i ∈ I
  · exact (d.on _ hi).line.mul ((d.on _ hi).prime _ hg) he
  · simp only [(d.off _ hi).1,mem_singleton] at he ⊢
    rw [he,mul_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma transport (hg : g ∈ H) (hX : X ∈ cells V) (hx : x ∈ X) (hy : y ∈ X) :
    cell V (g • x) = cell V (g • y) :=
  d.cell_eq (mem_cell.mpr (d.act_parallel hg hX hx hy))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma cell_axis {a : F i} (ha : a ∈ V i) (x : Space F) :
    cell V (x+Pi.single i a) = cell V x :=
  d.cell_eq (mem_image.mpr ⟨_,d.block_axis ha,rfl⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma axis_set {a : F i} (ha : a ∈ V i) (x : Space F) (hX : X ∈ cells V) :
    x+Pi.single i a ∈ X ↔ x ∈ X := by
  rw [d.within hX,d.within hX,d.cell_axis ha]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma good (hX : X ∈ cells V) (hx : x ∈ X) (hy : y ∈ X)
    (h : GoodInput c I x) : GoodInput c I y := by
  intro i hi
  rw [d.same_off hX hy hx hi]
  exact h i hi

omit d in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma shifts_sum (V : ∀ i, Finset (F i)) (a : Space F → ℝ) (x : Space F) :
    (∑ t ∈ blockSet V, a (x+t)) = ∑ y ∈ cell V x, a y :=
  (sum_image (add_right_injective x).injOn).symm

end Bands

end Erdos89.Symmetry

end
end
