import Mathlib
import Conjectures.Erdos.P89.Conjugation
import Conjectures.Erdos.P89.DoubleDigit

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- LocalDigits -/
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev val (v : Place 𝕜) := v.valuation 𝕜
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev O (v : Place 𝕜) := (val v).valuationSubring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Res (v : Place 𝕜) := IsLocalRing.ResidueField (O v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem integer (v : Place 𝕜) (x : 𝓞 𝕜) : val v (algebraMap _ 𝕜 x) ≤ 1 :=
  (v.valuation_of_algebraMap x).le.trans (v.intValuation_le_one _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def inc (v : Place 𝕜) : 𝓞 𝕜 →+* O v :=
  (algebraMap (𝓞 𝕜) 𝕜).codRestrict (O v) (fun x => integer v x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem residue_eq {a b : O v} :
    IsLocalRing.residue _ a = IsLocalRing.residue _ b ↔ val v ((a:𝕜)-b) < 1 := by
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,
    Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def reduce (v : Place 𝕜) : (𝓞 𝕜 ⧸ v.asIdeal) →+* Res v :=
  Ideal.Quotient.lift _ ((IsLocalRing.residue (O v)).comp (inc v)) (by
    intro a ha
    rw [RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
      Valuation.mem_maximalIdeal_iff 𝕜 (val v)]
    exact (v.valuation_lt_one_iff_mem a).mpr ha)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem onto (v : Place 𝕜) : Function.Surjective (reduce v) := by
  intro r
  obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective r
  have ha : val v a ≤ 1 := a.property
  obtain ⟨x,hx⟩ := v.exists_valuation_sub_lt_of_integer ha 1
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  change IsLocalRing.residue _ (inc v x) = IsLocalRing.residue _ a
  rw [residue_eq]
  exact hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem card_res (v : Place 𝕜) : Nat.card (Res v) = Ideal.absNorm v.asIdeal := by
  let _ : v.asIdeal.IsMaximal := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  rw [Ideal.absNorm_eq_natCard]
  exact Nat.card_congr (Equiv.ofBijective _ ⟨(reduce v).injective, onto v⟩).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance resFinite (v : Place 𝕜) : Finite (Res v) :=
  Nat.finite_of_card_ne_zero (by rw [card_res]; exact mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev prime (v : Place 𝕜) := ringChar (Res v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem natPrime (v : Place 𝕜) : Nat.Prime (prime v) :=
  CharP.char_is_prime (Res v) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def red (v : Place 𝕜) (x : 𝕜) : Res v :=
  if h : val v x ≤ 1 then IsLocalRing.residue _ (⟨x,h⟩ : O v) else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem red_eq (hx : val v x ≤ 1) :
    red v x = IsLocalRing.residue _ (⟨x,hx⟩ : O v) := dif_pos hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem red_zero_iff (hx : val v x ≤ 1) : red v x = 0 ↔ val v x < 1 := by
  rw [red_eq hx,IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem red_ne (hx : val v x = 1) : red v x ≠ 0 :=
  mt (red_zero_iff hx.le).mp hx.not_lt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem red_iff (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    red v x = red v y ↔ val v (x-y) < 1 := by
  rw [red_eq hx,red_eq hy,residue_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem red_add (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    red v (x+y) = red v x + red v y := by
  rw [red_eq ((Valuation.map_add _ _ _).trans (max_le hx hy)),red_eq hx,red_eq hy,← map_add]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem red_mul (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    red v (x*y) = red v x * red v y := by
  rw [red_eq (show val v (x*y) ≤ 1 by rw [map_mul]; exact mul_le_one₀ hx zero_le hy),
      red_eq hx,red_eq hy]
  exact map_mul (IsLocalRing.residue (O v)) (⟨x,hx⟩ : O v) (⟨y,hy⟩ : O v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem red_zero (v : Place 𝕜) : red v 0 = 0 := by
  rw [red_eq (show val v 0 ≤ 1 by simp)]
  exact map_zero (IsLocalRing.residue (O v))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem red_one (v : Place 𝕜) : red v 1 = 1 := by
  rw [red_eq (map_one (val v)).le]
  exact map_one (IsLocalRing.residue (O v))

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def uniform (v : Place 𝕜) : 𝕜 := algebraMap _ 𝕜 v.intValuation_exists_uniformizer.choose

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem val_uniform (v : Place 𝕜) : val v (uniform v) = WithZero.exp (-1 : ℤ) :=
  (v.valuation_of_algebraMap _).trans v.intValuation_exists_uniformizer.choose_spec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem upos (v : Place 𝕜) : 0 < val v (uniform v) :=
  (val_uniform v).symm ▸ WithZero.exp_pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem une (v : Place 𝕜) : uniform v ≠ 0 := (val v).ne_zero_iff.mp (upos v).ne'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ult (v : Place 𝕜) : val v (uniform v) < 1 := by
  rw [val_uniform,← WithZero.exp_zero (M := ℤ),WithZero.exp_lt_exp]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem val_lt_one : val v x < 1 ↔ val v x ≤ val v (uniform v) := by
  by_cases h : val v x = 0
  · rw [h]; exact iff_of_true zero_lt_one (upos v).le
  rw [val_uniform,← WithZero.exp_log h,← WithZero.exp_zero (M := ℤ),
    WithZero.exp_lt_exp,WithZero.exp_le_exp]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem val_uniform_mul : val v (uniform v*x) < 1 ↔ val v x ≤ 1 := by
  rw [val_lt_one,map_mul, mul_le_iff_le_one_right (upos v)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev lattice (v : Place 𝕜) := (O v).toSubring.toAddSubgroup
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Coset (v : Place 𝕜) := 𝕜 ⧸ lattice v
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cls (v : Place 𝕜) : 𝕜 →+ Coset v := QuotientAddGroup.mk' _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem reps (v : Place 𝕜) : Function.Surjective (cls v) :=
  QuotientAddGroup.mk'_surjective _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem cls_zero : cls v x = 0 ↔ val v x ≤ 1 :=
  QuotientAddGroup.eq_zero_iff _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cls_eq : cls v x = cls v y ↔ val v (x-y) ≤ 1 := by
  rw [← sub_eq_zero,← map_sub,cls_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def times (h : val v u ≤ 1) : Coset v →+ Coset v :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft u) (by
    intro x hx
    change val v (u*x) ≤ 1
    rw [map_mul]
    exact mul_le_one₀ h zero_le hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem times_cls (h : val v u ≤ 1) (x : 𝕜) :
    times h (cls v x) = cls v (u*x) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def step (v : Place 𝕜) := times (ult v).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem step_cls (v : Place 𝕜) (x : 𝕜) :
    step v (cls v x) = cls v (uniform v*x) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem times_commute (h : val v u ≤ 1) (x : Coset v) :
    step v (times h x) = times h (step v x) := by
  obtain ⟨x,rfl⟩ := reps v x
  simp only [step_cls,times_cls,mul_left_comm (uniform v) u]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def repr (v : Place 𝕜) (x : Coset v) : 𝕜 := (reps v x).choose

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem cls_repr (v : Place 𝕜) (x : Coset v) : cls v (repr v x) = x :=
  (reps v x).choose_spec

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def digit (v : Place 𝕜) (x : Coset v) : Res v := red v (uniform v * repr v x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem digit_cls (hx : val v (uniform v*x) ≤ 1) :
    digit v (cls v x) = red v (uniform v*x) := by
  have hr : val v (uniform v * repr v (cls v x)) ≤ 1 := by
    rw [← cls_zero,← step_cls,cls_repr,step_cls,cls_zero]
    exact hx
  apply (red_iff hr hx).mpr
  rw [← mul_sub,val_uniform_mul,← cls_eq,cls_repr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem digit_zero (v : Place 𝕜) : digit v 0 = 0 := by
  simpa using digit_cls (v := v) (x := 0) (by simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem digit_add (v : Place 𝕜) (a b : Coset v) (ha : step v a = 0) (hb : step v b = 0) :
    digit v (a+b) = digit v a + digit v b := by
  obtain ⟨x,rfl⟩ := reps v a
  obtain ⟨y,rfl⟩ := reps v b
  rw [step_cls,cls_zero] at ha hb
  rw [← map_add,digit_cls (by rw [mul_add]; exact (Valuation.map_add _ _ _).trans (max_le ha hb)),digit_cls ha,digit_cls hb,mul_add,red_add ha hb]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem faithful (v : Place 𝕜) (a : Coset v) (ha : step v a = 0) (h : digit v a = 0) :
    a = 0 := by
  obtain ⟨x,rfl⟩ := reps v a
  rw [step_cls,cls_zero] at ha
  rwa [digit_cls ha,red_zero_iff ha,val_uniform_mul,← cls_zero] at h

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem val_ne (h : val v u = 1) : u ≠ 0 :=
  (val v).ne_zero_iff.mp (h.trans_ne one_ne_zero)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem times_bijective (h : val v u = 1) : Function.Bijective (times h.le) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨x,rfl⟩ := reps v a
    rwa [times_cls,cls_zero,map_mul,h,one_mul,← cls_zero] at ha
  · intro a
    obtain ⟨x,rfl⟩ := reps v a
    exact ⟨cls v (x/u),by rw [times_cls,mul_div_cancel₀ _ (val_ne h)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def action (v : Place 𝕜) (u : 𝕜) : Coset v ≃+ Coset v :=
  if hu : val v u = 1 then AddEquiv.ofBijective _ (times_bijective hu) else AddEquiv.refl _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem action_apply (hu : val v u = 1) (a : Coset v) :
    action v u a = times hu.le a := by rw [action,dif_pos hu]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem action_cls (hu : val v u = 1) (x : 𝕜) :
    action v u (cls v x) = cls v (u*x) := by rw [action_apply hu,times_cls]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem action_commutes (hu : val v u = 1) : commutes (step v) (action v u) := by
  intro a
  rw [action_apply hu,action_apply hu,times_commute]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem action_digit (hu : val v u = 1) {a : Coset v} (ha : step v a = 0) :
    digit v (action v u a) = red v u * digit v a := by
  obtain ⟨x,rfl⟩ := reps v a
  rw [step_cls,cls_zero] at ha
  have h : val v (uniform v*(u*x)) ≤ 1 := by
    rw [mul_left_comm,map_mul,hu,one_mul]
    exact ha
  rw [action_cls hu,digit_cls h,digit_cls ha,mul_left_comm,red_mul hu.le ha]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem digit_eq {a b : Coset v} (ha : step v a = 0) (hb : step v b = 0)
    (he : digit v a = digit v b) : a = b := by
  apply sub_eq_zero.mp
  apply faithful v _ (by rw [map_sub,ha,hb,sub_self])
  have ht := digit_add v (a-b) b (by rw [map_sub,ha,hb,sub_self]) hb
  rw [sub_add_cancel,he] at ht
  exact (add_right_cancel (ht.symm.trans (zero_add _).symm))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem action_agrees (hu : val v u = 1) (hw : val v w = 1) (he : red v u = red v w) :
    agrees (step v) (AddMonoidHom.id _) (action v u) (action v w) := by
  intro a ha
  change action v u a = action v w a
  apply digit_eq
  · rw [action_commutes hu _,ha,map_zero]
  · rw [action_commutes hw _,ha,map_zero]
  · rw [action_digit hu ha,action_digit hw ha,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def code (v : Place 𝕜) (i : ℕ) : 𝕜 →+ Coset v :=
  (cls v).comp (AddMonoidHom.mulRight (uniform v ^ i)⁻¹)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem code_eq (v : Place 𝕜) (i : ℕ) (x : 𝕜) :
    code v i x = cls v (x/uniform v^i) := by rw [div_eq_mul_inv]; rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem code_step (v : Place 𝕜) (i : ℕ) (x : 𝕜) :
    step v (code v (i+1) x) = code v i x := by
  rw [code_eq,code_eq,step_cls,pow_succ']
  congr 1
  have h := une v
  field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem code_scale (hu : val v u = 1) (i : ℕ) (x : 𝕜) :
    code v i (u*x) = action v u (code v i x) := by
  rw [code_eq,code_eq,action_cls hu,mul_div_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem code_base (v : Place 𝕜) (x : 𝕜) : code v 0 x = cls v x := by simp [code_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem code_one (hx : val v x ≤ 1) : digit v (code v 1 x) = red v x := by
  rw [code_eq,pow_one,digit_cls (by rw [mul_div_cancel₀ _ (une v)];exact hx),
    mul_div_cancel₀ _ (une v)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem one_iff : code v 1 x = code v 1 y ↔ val v (x-y) < 1 := by
  rw [← sub_eq_zero,← map_sub,code_eq,pow_one,cls_zero,Valuation.map_div,
    div_le_one₀ (upos _),val_lt_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem one_res (hx : val v x ≤ 1) (hy : val v y ≤ 1) :
    code v 1 x = code v 1 y ↔ red v x = red v y := one_iff.trans (red_iff hx hy).symm

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem deep_ne (v : Place 𝕜) (hx : x ≠ 0) : ∀ᶠ i in atTop, code v i x ≠ 0 := by
  have h := (val v).ne_zero_iff.mpr hx
  filter_upwards [eventually_ge_atTop ((val v x).log.natAbs + 1)] with i hi
  rw [code_eq,Ne,cls_zero,Valuation.map_div, map_pow,
    div_le_one₀ (pow_pos (upos _) _),val_uniform,← WithZero.exp_nsmul,← WithZero.exp_log h,
    WithZero.exp_le_exp,nsmul_eq_mul]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem separate {α : Type*} {P : Finset α} {X : α → 𝕜} (v : Place 𝕜)
    (hx : Set.InjOn X P) :
    ∀ᶠ i : ℕ in atTop, Set.InjOn (code v i ∘ X) P := by
  suffices h : ∀ᶠ i : ℕ in atTop, ∀ x ∈ P, ∀ y ∈ P, code v i (X x) = code v i (X y) → x = y
    from h.mono fun _ hi _ ha _ hb => hi _ ha _ hb
  apply (eventually_all_finset P).mpr
  intro x ha
  apply (eventually_all_finset P).mpr
  intro y hb
  by_cases h : x = y
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [deep_ne v (sub_ne_zero.mpr (mt (hx ha hb) h))] with i hi
  rw [map_sub,Ne,sub_eq_zero] at hi
  exact fun e => (hi e).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem digit_order (v : Place 𝕜) : primeOrder (step v) (prime v) := by
  let d : Digits Unit :=
    { G := fun _ => Coset v
      R := fun _ => Res v
      p := fun _ => prime v
      prime := fun _ => natPrime v
      inj := fun _ _ _ => Subsingleton.elim _ _
      step := fun _ => step v
      digit := fun _ => digit v
      zero := fun _ => digit_zero v
      add := fun _ => digit_add v
      faithful := fun _ => faithful v }
  exact d.order ()

variable {β : Type} [DecidableEq β] [Fintype β]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def system (V : β → Place 𝕜) (h : Function.Injective (prime ∘ V)) : Digits β where
  G i := Coset (V i)
  R i := Res (V i)
  p i := prime (V i)
  prime i := natPrime (V i)
  inj := h
  step i := step (V i)
  digit i := digit (V i)
  zero i := digit_zero (V i)
  add i := digit_add (V i)
  faithful i := faithful (V i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def diagonal {V : β → Place 𝕜} (h : Function.Injective (prime ∘ V)) (u : β × Bool → 𝕜) :
    (system V h).Space ≃+ (system V h).Space :=
  AddEquiv.piCongrRight (Ms := fun i : β × Bool => Coset (V i.1))
    (Ns := fun i : β × Bool => Coset (V i.1)) (fun i => action (V i.1) (u i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem diagonals {V : β → Place 𝕜} (h : Function.Injective (prime ∘ V)) {u : β × Bool → 𝕜}
    (hu : ∀ i, val (V i.1) (u i) = 1) :
    Diagonal (system V h) (diagonal h u) (fun i => red (V i.1) (u i)) := by
  constructor
  · intro S e a
    funext i
    change (if S i then drop (step (V i.1)) (e i) (action (V i.1) (u i) (a i)) else 0) =
      action (V i.1) (u i) (if S i then drop (step (V i.1)) (e i) (a i) else 0)
    split
    · exact (action_commutes (hu i)).iter _ _
    · exact (map_zero _).symm
  · exact fun i => red_ne (hu i)
  · exact fun _ ha i => action_digit (hu i) (ha i)

end Erdos89.FinitePlace

end
end


/- PairReading -/
section
noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

structure Axis (P : Finset ℂ) (F : StableField) (b : Bool) where
  atPt : ℂ → F.K
  ratio : ℂ
  nz : ratio ≠ 0
  sub : ∀ x ∈ P, ∀ y ∈ P, ((atPt x - atPt y : F.K) : ℂ) = ratio * twist b (x-y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def asField (F : StableField) (z : ℂ) : F.K := if h : z ∈ F.K then ⟨z,h⟩ else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem asField_coe (h : x ∈ F.K) : ((asField F x : F.K) : ℂ) = x := by
  rw [asField,dif_pos h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem twist_mul (b : Bool) (x y : ℂ) : twist b (x*y) = twist b x * twist b y := by
  cases b <;> simp [twist]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def side (o b : Bool) := if o then !b else b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem twist_xor (b o : Bool) (x : ℂ) : twist (side o b) (twist o x) = twist b x := by
  cases b <;> cases o <;> simp [twist,side]

namespace Axis
variable (X : Axis P F b) (Y : Axis P F (side o b))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def original (a : Realization P F) (b : Bool) : Axis P F b where
  atPt x := asField F (twist b (a.u*x+a.v))
  ratio := twist b a.u
  nz := by cases b <;> simp [twist,a.hu]
  sub := by
    intro x hx y hy
    have hh (t) (ht : t ∈ P) : twist b (a.u*t+a.v) ∈ F.K := by
      cases b
      · exact a.image t ht
      · exact F.stable _ (a.image t ht)
    change (asField F _ : ℂ) - (asField F _ : ℂ) = _
    rw [asField_coe (hh _ hx),asField_coe (hh _ hy),← twist_sub, add_sub_add_right_eq_sub,← mul_sub,twist_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def adjust (u w : F.K) (hu : u ≠ 0) : Axis P F b where
  atPt x := u * X.atPt x + w
  ratio := u * X.ratio
  nz := mul_ne_zero (by exact_mod_cast hu) X.nz
  sub := by
    intro x hx y hy
    rw [add_sub_add_right_eq_sub,← mul_sub]
    change (u:ℂ) * ((X.atPt x - X.atPt y : F.K) : ℂ) = _
    rw [X.sub _ hx _ hy,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inj : Set.InjOn X.atPt P := by
  intro x hx y hy he
  have h := X.sub x hx y hy
  rw [he,sub_self] at h
  have hh : twist b (x-y) = 0 := (mul_eq_zero.mp h.symm).resolve_left X.nz
  exact sub_eq_zero.mp ((twist_iso b).injective (hh.trans (by cases b <;> simp [twist])))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def delta (s : Segment) := X.atPt s.2 - X.atPt s.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem delta_ne {s : Segment} (hs : s ∈ P.offDiag) : X.delta s ≠ 0 :=
  sub_ne_zero.mpr (X.inj.ne (mem_offDiag.mp hs).2.1 (mem_offDiag.mp hs).1
    (mem_offDiag.mp hs).2.2.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def factor (g : Motion) : ℂ := Y.ratio / X.ratio * twist (side o b) g.u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem scale_eq (hx : x ∈ dom o P g) (hy : y ∈ dom o P g) :
    ((Y.atPt (send o g x) - Y.atPt (send o g y) : F.K) : ℂ) =
    X.factor Y g * ((X.atPt x - X.atPt y : F.K) : ℂ) := by
  rw [Y.sub _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2,
    X.sub _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1]
  unfold send Motion.act factor
  rw [add_sub_add_right_eq_sub,← mul_sub,← twist_sub,twist_mul,twist_xor]
  field_simp [X.nz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem valid (hg : 2 ≤ Spin.freq o P g) : X.factor Y g ∈ F.K := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hg
  have h := X.scale_eq Y hx hy
  have hx' := (mem_filter.mp hx).1
  have hy' := (mem_filter.mp hy).1
  have hn : ((X.atPt x - X.atPt y : F.K) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr (X.inj.ne hx' hy' hne))
  rw [← (div_eq_iff hn).mpr h]
  exact F.K.div_mem (Subtype.property _) (Subtype.property _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def slope (g : Motion) : F.K := asField F (X.factor Y g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slope_coe (hg : 2 ≤ Spin.freq o P g) : (X.slope Y g : ℂ) = X.factor Y g :=
  asField_coe (X.valid Y hg)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem scale (hg : 2 ≤ Spin.freq o P g) (hx : x ∈ dom o P g) (hy : y ∈ dom o P g) :
    Y.atPt (send o g x) - Y.atPt (send o g y) = X.slope Y g * (X.atPt x - X.atPt y) := by
  apply Subtype.ext
  change ((Y.atPt _ - Y.atPt _ : F.K) : ℂ) = (X.slope Y g : ℂ) * ((X.atPt x - X.atPt y : F.K) : ℂ)
  rw [X.slope_coe Y hg,X.scale_eq Y hx hy]

end Axis

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

namespace Axis
variable (X : Axis P F b) (Y : Axis P F (side o b))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem moved (hz : z ∈ all P) :
    Y.delta z.2 = X.slope Y (move o z) * X.delta z.1 := by
  have h := X.scale Y (freq_two o hz) (snd_mem o hz) (fst_mem o hz)
  rw [send_snd o hz,send_fst] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slope_ne (hz : z ∈ all P) : X.slope Y (move o z) ≠ 0 := by
  intro he
  have h := X.moved Y hz
  rw [he,zero_mul] at h
  exact Y.delta_ne (mem_comparisons.mp hz).2.1 h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem prod_factor (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hg : ‖g.u‖ = 1) :
    X.factor Y g * X'.factor Y' g = Y.ratio/X.ratio * (Y'.ratio/X'.ratio) := by
  have he : side o (!b) = !(side o b) := by cases b <;> cases o <;> rfl
  have hh : twist (side o b) g.u * twist (side o (!b)) g.u = 1 := by
    rw [he,twist_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,twist_norm,hg]
    norm_num
  unfold factor
  rw [mul_mul_mul_comm,hh,mul_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem prod_slope (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hg : ‖g.u‖ = 1)
    (hg' : 2 ≤ Spin.freq o P g) :
    ((X.slope Y g * X'.slope Y' g : F.K) : ℂ) = Y.ratio/X.ratio * (Y'.ratio/X'.ratio) := by
  change (X.slope Y g : ℂ) * (X'.slope Y' g : ℂ) = _
  rw [X.slope_coe Y hg',X'.slope_coe Y' hg',X.prod_factor Y X' Y' hg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem product_same (X' : Axis P F (!b)) (Y' : Axis P F (side o (!b))) (hz : z ∈ all P)
    (hw : w ∈ all P) :
    X.slope Y (move o z) * X'.slope Y' (move o z) =
    X.slope Y (move o w) * X'.slope Y' (move o w) := by
  apply Subtype.ext
  exact (X.prod_slope Y X' Y' (unit_move _ hz) (freq_two _ hz)).trans
    (X.prod_slope Y X' Y' (unit_move _ hw) (freq_two _ hw)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def anchor (P : Finset ℂ) (o : Bool) (g : Motion) :=
  if h : (dom o P g).Nonempty then h.choose else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def trans (g : Motion) :=
  Y.atPt (send o g (anchor P o g)) - X.slope Y g * X.atPt (anchor P o g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem formula (hg : 2 ≤ Spin.freq o P g) (hx : x ∈ dom o P g) :
    Y.atPt (send o g x) = X.slope Y g * X.atPt x + X.trans Y g := by
  have ha : anchor P o g ∈ dom o P g := by
    have hh : (dom o P g).Nonempty := ⟨x,hx⟩
    rw [anchor,dif_pos hh]
    exact hh.choose_spec
  have he := X.scale Y hg hx ha
  unfold trans
  linear_combination he

variable (Y : Axis P F b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev coeff := X.slope (o := false) Y
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev shift := X.trans (o := false) Y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem opposite_coeff (hz : z ∈ all P) :
    X.coeff Y (ofPair (opposite z)) = - X.coeff Y (ofPair z) := by
  have h₁ := X.moved (o := false) Y hz |>.symm
  have h₂ := X.moved (o := false) Y (opposite_mem hz) |>.symm
  apply mul_right_cancel₀ (X.delta_ne (mem_comparisons.mp hz).1)
  rw [neg_mul]
  change X.coeff Y (ofPair (opposite z)) * X.delta z.1 = Y.delta (opposite z).2 at h₂
  change X.coeff Y (ofPair z) * X.delta z.1 = Y.delta z.2 at h₁
  rw [h₂,h₁]
  exact (neg_sub _ _).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coeff_unit (hz : z ∈ all P) (hs : val p (X.delta z.1) = 1)
    (ht : val p (Y.delta z.2) = 1) : val p (X.coeff Y (ofPair z)) = 1 := by
  have h : Y.delta z.2 = X.coeff Y (ofPair z) * X.delta z.1 := X.moved (o := false) Y hz
  rw [h,map_mul,hs,mul_one] at ht
  exact ht

end Axis

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

namespace Axis
variable (X Y : Axis P F b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem first (hz : z ∈ all P) :
    Y.atPt z.2.1 = X.coeff Y (ofPair z) * X.atPt z.1.1 + X.shift Y (ofPair z) := by
  have h := X.formula (o := false) Y (freq_two _ hz) (fst_mem _ hz)
  rw [send_fst] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem last (hz : z ∈ all P) :
    Y.atPt z.2.2 = X.coeff Y (ofPair z) * X.atPt z.1.2 + X.shift Y (ofPair z) := by
  have h := X.formula (o := false) Y (freq_two _ hz) (snd_mem _ hz)
  rw [send_snd _ hz] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def labels (p : Place F.K) (n : ℕ) := code p n ∘ X.atPt

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def linear (p : Place F.K) (g : Motion) := action p (X.coeff Y g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tag (p : Place F.K) (g : Motion) := red p (X.coeff Y g)

structure UnitPair (p : Place F.K) (A : Finset Comparison) : Prop where
  sub : A ⊆ all P
  src : ∀ z ∈ A, val p (X.delta z.1) = 1
  tgt : ∀ z ∈ A, val p (Y.delta z.2) = 1

namespace UnitPair
variable {X Y : Axis P F b} (h : X.UnitPair Y p A)

include h in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem unit (hz : z ∈ A) : val p (X.coeff Y (ofPair z)) = 1 :=
  X.coeff_unit Y (h.sub hz) (h.src z hz) (h.tgt z hz)

include h in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem unit' (hg : g ∈ A.image ofPair) : val p (X.coeff Y g) = 1 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact h.unit hz

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def affine (h : X.UnitPair Y p A) (n : ℕ) :
    Affine A (X.labels p n) (Y.labels p n) where
  linear := X.linear Y p
  shift := code p n ∘ X.shift Y
  first := by
    intro z hz
    simp only [linear,labels,Function.comp_apply,X.first Y (h.sub hz),
      map_add,code_scale (h.unit hz)]
  last := by
    intro z hz
    simp only [linear,labels,Function.comp_apply,X.last Y (h.sub hz),
      map_add,code_scale (h.unit hz)]
  across := by
    intro z hz
    have he := X.first Y (opposite_mem (h.sub hz))
    rw [X.opposite_coeff Y (h.sub hz),neg_mul] at he
    change code p n (Y.atPt (opposite z).2.1) = _
    rw [he,map_add,map_neg,code_scale (h.unit hz)]
    rfl
  cross := by
    intro z hz
    have he := X.last Y (opposite_mem (h.sub hz))
    rw [X.opposite_coeff Y (h.sub hz),neg_mul] at he
    change code p n (Y.atPt (opposite z).2.2) = _
    rw [he,map_add,map_neg,code_scale (h.unit hz)]
    rfl
  same := by
    intro z hz w hw he
    have hh := congrArg (X.coeff Y) he
    rw [X.opposite_coeff Y (h.sub hz),X.opposite_coeff Y (h.sub hw),neg_inj] at hh
    rw [linear,linear,hh]

include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem travel (hu : U ⊆ P) (n : ℕ) :
    transports (A.image ofPair) U P (X.labels p n) (Y.labels p n) (X.linear Y p) := by
  intro g hg x hx hx' y hy hy'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  have he : Y.atPt ((ofPair z).act x) - Y.atPt ((ofPair z).act y) =
      X.coeff Y (ofPair z) * (X.atPt x - X.atPt y) :=
    X.scale (o := false) Y (freq_two false (h.sub hz))
      (mem_filter.mpr ⟨hu hx,hx'⟩) (mem_filter.mpr ⟨hu hy,hy'⟩)
  simp only [linear,labels,Function.comp_apply,← map_sub,he,code_scale (h.unit hz)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem determined :
    Local.determined A (X.labels p 1) (Y.labels p 1) (X.tag Y p) := by
  intro z hz w hw h₁ h₂ h₃ h₄
  have hs : red p (X.delta z.1) = red p (X.delta w.1) := by
    apply (one_res (h.src _ hz).le (h.src _ hw).le).mp
    unfold labels at h₁ h₂
    simp only [Function.comp_apply] at h₁ h₂
    rw [delta,delta,map_sub,map_sub,h₁,h₂]
  have ht : red p (Y.delta z.2) = red p (Y.delta w.2) := by
    apply (one_res (h.tgt _ hz).le (h.tgt _ hw).le).mp
    unfold labels at h₃ h₄
    simp only [Function.comp_apply] at h₃ h₄
    rw [delta,delta,map_sub,map_sub,h₃,h₄]
  have hh (z) (hz : z ∈ A) :
      red p (Y.delta z.2) = X.tag Y p (ofPair z) * red p (X.delta z.1) := by
    rw [show Y.delta z.2 = X.coeff Y (ofPair z) * X.delta z.1 from
      X.moved (o := false) Y (h.sub hz)]
    exact red_mul (h.unit hz).le (h.src _ hz).le
  rw [hh _ hz,hh _ hw,hs] at ht
  exact mul_right_cancel₀ (red_ne (h.src _ hw)) ht

end UnitPair
end Axis

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

namespace Axis
variable (X : Axis P F b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def residue (p : Place F.K) (x : ℂ) := red p (X.atPt x)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def inside (p : Place F.K) (U : Finset ℂ) := ∀ x ∈ U, val p (X.atPt x) ≤ 1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def units (p : Place F.K) (D : Finset Segment) := ∀ s ∈ D, val p (X.delta s) = 1
structure Normal (p : Place F.K) (U V : Finset ℂ) : Prop where
  bounded : X.inside p (U ∪ V)
  cut : X.units p (U ×ˢ V)

variable {X} {Y : Axis P F b}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inside.labels_iff (h : X.inside p U) (hx : x ∈ U) (hy : y ∈ U) :
    X.labels p 1 x = X.labels p 1 y ↔ X.residue p x = X.residue p y :=
  one_res (h _ hx) (h _ hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inside.count (h : X.inside p U) :
    (U.image (X.labels p 1)).card = (U.image (X.residue p)).card := by
  have hi : Set.InjOn (digit p) (U.image (X.labels p 1)) := by
    intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    apply (h.labels_iff ha hb).mpr
    exact (code_one (h a ha)).symm.trans (he.trans (code_one (h b hb)))
  rw [← card_image_of_injOn hi,image_image]
  exact congrArg card (image_congr (fun x hx => code_one (h _ hx)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inside.size (_h : X.inside p U) :
    (U.image (X.residue p)).card ≤ Ideal.absNorm p.asIdeal := by
  let _ := Fintype.ofFinite (Res p)
  rw [← card_res, Nat.card_eq_fintype_card]
  exact card_le_univ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Normal.scalar (h : X.Normal p U V) (hu : U ⊆ P) (hv : V ⊆ P)
    (he : ((U.image (X.residue p)).card:ℝ) ≤ B)
    (ht : ∀ i ∈ I, ∃ Y : Axis P F b, Y.units p (G i)) :
    ScalarData P U V I G H B (X.labels p) (step p) := by
  refine ⟨fun i => funext (fun x => code_step p i (X.atPt x)), separate p X.inj, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [labels,Function.comp_apply,code_base,cls_zero]
    exact h.bounded x hx
  · rw [inside.count (X := X) (p := p) (U := U)
        (fun _ hx => h.bounded _ (mem_union_left _ hx))]
    exact he
  · intro n i hi A ha hs hg
    obtain ⟨Y,hh⟩ := ht _ hi
    have a : X.UnitPair Y p A :=
      ⟨ha.direct.all,fun _ hx => h.cut _ (hs _ hx),fun _ hx => hh _ (hg _ hx)⟩
    exact ⟨_,⟨a.affine n⟩⟩
  · intro i hi A ha hs hg
    obtain ⟨Y,hh⟩ := ht _ hi
    have a : X.UnitPair Y p A :=
      ⟨ha.direct.all,fun _ hx => h.cut _ (hs _ hx),fun _ hx => hh _ (hg _ hx)⟩
    refine ⟨Y.labels p,X.linear Y p,(fun g x => if step p x = 0 then X.linear Y p g x else 0),
      (a.affine 1).link ha.direct.all,?_,a.travel (union_subset hu hv),fun _ hg => action_commutes (a.unit' hg),?_⟩
    · intro z hz w hw h₁ h₂ h₃ h₄
      have hh := action_agrees (a.unit hz) (a.unit hw) (a.determined _ hz _ hw h₁ h₂ h₃ h₄)
      funext x
      dsimp only
      split
      · exact hh x (by assumption)
      · rfl
    · intro z hz w hw he x hx
      simpa only [hx,if_true,AddMonoidHom.id_apply] using congrFun he x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Normal.characteristic (a : Bed P U V I G C H K Q Z) (r : Reserves K Z B M k m)
    (h : X.Normal p U V)
    (hc : ∀ x ∈ U, ∀ y ∈ U, X.residue p x = X.residue p y)
    (ht : ∀ i ∈ I, ∃ Y : Axis P F b, Y.units p (G i)) :
    (prime p:ℝ) < M^50 := by
  have hh : X.inside p U := fun _ hx => h.bounded _ (mem_union_left _ hx)
  have he : ((U.image (X.residue p)).card:ℝ) ≤ B := by
    have h₁ : (U.image (X.residue p)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
      exact hc _ hu _ hv
    exact le_trans (by exact_mod_cast h₁ : ((U.image (X.residue p)).card:ℝ) ≤ 1)
      (by linarith [r.base,r.ge])
  exact (h.scalar (H := H) a.side₁ a.side₂ he ht).characteristic a r
    (digit_order p) (fun _ hx _ hy => (hh.labels_iff hx hy).mpr (hc _ hx _ hy))

end Axis

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {β : Type} [DecidableEq β] [Fintype β]
    {places : β → Place F.K} {colors : β → Bool} {e : β × Bool → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Axes (P : Finset ℂ) (F : StableField) (colors : β → Bool) :=
  (j : β × Bool) → Axis P F (side j.2 (colors j.1))

namespace Axes
variable (h : Function.Injective (prime ∘ places)) (X Y : Axes P F colors)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def levels : (system places h).Tower := fun j => (X j).labels (places j.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def vector (g : Motion) : β × Bool → F.K := fun j => (X j).coeff (Y j) g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tags (g : Motion) : (system places h).Scalars := fun j =>
  (X j).tag (Y j) (places j.1) g

variable {X Y} (a : ∀ j, (X j).UnitPair (Y j) (places j.1) A)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def changeAt (a : ∀ j, (X j).UnitPair (Y j) (places j.1) A) (e : β × Bool → ℕ) :
    Affine A (jointDepth _ (levels h X) e) (jointDepth _ (levels h Y) e) where
  linear g := diagonal h (vector X Y g)
  shift g j := ((a j).affine (e j)).shift g
  first z hz := funext fun j => ((a j).affine (e j)).first z hz
  last z hz := funext fun j => ((a j).affine (e j)).last z hz
  across z hz := funext fun j => ((a j).affine (e j)).across z hz
  cross z hz := funext fun j => ((a j).affine (e j)).cross z hz
  same := by
    intro z hz w hw he
    apply AddEquiv.ext
    intro x
    funext j
    exact DFunLike.congr_fun (((a j).affine (e j)).same z hz w hw he) (x j)

include a h in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair (hz : z ∈ A) (hw : w ∈ A) (i : β) :
    tags h X Y (ofPair z) (i,false) * tags h X Y (ofPair z) (i,true) =
    tags h X Y (ofPair w) (i,false) * tags h X Y (ofPair w) (i,true) := by
  change red (places i) _ * red (places i) _ = red (places i) _ * red (places i) _
  rw [← red_mul ((a (i,false)).unit hz).le ((a (i,true)).unit hz).le,
    ← red_mul ((a (i,false)).unit hw).le ((a (i,true)).unit hw).le]
  exact congrArg (red (places i)) ((X (i,false)).product_same (o := false) (Y (i,false))
    (X (i,true)) (Y (i,true)) ((a (i,false)).sub hz) ((a (i,false)).sub hw))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lowest (X : Axes P F colors) (he : ∀ i, 1 ≤ e i) (x : ℂ) (j : β × Bool) :
    drop ((system places h).step j.1) (e j - 1) (jointDepth _ (levels h X) e x j) =
      (X j).labels (places j.1) 1 x :=
  depth_first (Y := (X j).labels (places j.1)) (p := step (places j.1))
    (fun i => funext (fun y => code_step (places j.1) i ((X j).atPt y))) x (he j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem groundAt (X : Axes P F colors) (he : ∀ i, 1 ≤ e i)
    (hu : ∀ j, val (places j.1) ((X j).atPt x) ≤ 1) :
    ground _ e (jointDepth _ (levels h X) e x) := by
  intro i
  have hh := lowest h X he x (i,false)
  apply (congrArg (step (places i)) hh).trans
  change step (places i) (code (places i) (0+1) _) = 0
  rw [code_step,code_base,cls_zero]
  exact hu (i,false)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem readAt (X : Axes P F colors) (he : ∀ i, 1 ≤ e i)
    (hu : ∀ j, val (places j.1) ((X j).atPt x) ≤ 1) (i : β) :
    baseDigit _ e (jointDepth _ (levels h X) e x) i =
      (X (i,false)).residue (places i) x :=
  (congrArg (digit (places i)) (lowest h X he x (i,false))).trans (code_one (hu (i,false)))

end Axes

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real NumberField IsDedekindDomain
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.FinitePlace

open Erdos89.Lattice Motion Local

variable {𝕜 : Type} [Field 𝕜] [NumberField 𝕜]
    {v : Place 𝕜} {x y u w : 𝕜} {i j k n : ℕ}

open Spin

variable {P U V : Finset ℂ} {F : StableField} {b c o : Bool} {x y : ℂ}
    {A : Finset Comparison} {z w : Comparison} {g : Motion} {D E : Finset Segment}
    {p : Place F.K}

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {β : Type} [DecidableEq β] [Fintype β]
    {places : β → Place F.K} {colors : β → Bool} {e : β × Bool → ℕ}

namespace Axes

variable (h : Function.Injective (prime ∘ places)) {X Y : Axes P F colors}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def reading (he : ∀ i, 1 ≤ e i) (a : ∀ j, (X j).UnitPair (Y j) (places j.1) A)
    (hu : U ∪ V ⊆ P) (hx : ∀ j, (X j).inside (places j.1) (U ∪ V))
    (hs : ∀ z ∈ A, z.1 ∈ U ×ˢ V) :
    Reading (system places h) P (U ∪ V) (jointDepth _ (levels h X) e) e A where
  Y := jointDepth _ (levels h Y) e
  act := changeAt h a e
  coeff := tags h X Y
  diag g hg := diagonals h (u := vector X Y g) (fun j => (a j).unit' hg)
  pair _ hz _ hw := pair h a hz hw
  travel := by
    intro g hg x h₁ h₂ y h₃ h₄
    exact funext fun j => (a j).travel hu (e j) g hg x h₁ h₂ y h₃ h₄
  under := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hs z hz)
    exact ⟨groundAt h X he (fun j => hx j _ (mem_union_left _ h₁)),
      groundAt h X he (fun j => hx j _ (mem_union_right _ h₂))⟩
  apart := by
    intro z hz i
    obtain ⟨h₁,h₂⟩ := mem_product.mp (hs z hz)
    have ha j := hx j _ (mem_union_left _ h₁)
    have hb j := hx j _ (mem_union_right _ h₂)
    rw [readAt h X he ha, readAt h X he hb]
    exact fun eq => ((a (i,false)).src z hz).not_lt
      ((red_iff (hb (i,false)) (ha (i,false))).mp eq.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem joint (hu : U ⊆ P) (hv : V ⊆ P)
    (hx : ∀ j, (X j).Normal (places j.1) U V)
    (hc : ∀ i, (Ideal.absNorm (places i).asIdeal : ℝ) ≤ B)
    (ht : ∀ i ∈ I, ∃ Y : Axes P F colors, ∀ j, (Y j).units (places j.1) (G i)) :
    JointData (system places h) P U V I G H B (levels h X) := by
  constructor
  · intro j
    have hs : (X j).inside (places j.1) U := fun _ hm =>
      (hx j).bounded _ (mem_union_left _ hm)
    have hr : ∀ i ∈ I, ∃ Y : Axis P F (side j.2 (colors j.1)), Y.units (places j.1) (G i) := by
      intro i hi
      obtain ⟨Y,hy⟩ := ht _ hi
      exact ⟨Y j,hy j⟩
    convert! (hx j).scalar (H := H) hu hv ((Nat.cast_le.mpr hs.size).trans (hc j.1)) hr using 1
  · intro e he i hi A ha hs hg
    obtain ⟨Y,hy⟩ := ht _ hi
    have a : ∀ j, (X j).UnitPair (Y j) (places j.1) A := fun j =>
      ⟨ha.direct.all,fun _ hz => (hx j).cut _ (hs _ hz),fun _ hz => hy j _ (hg _ hz)⟩
    exact ⟨reading h he a (union_subset hu hv) (fun j => (hx j).bounded) hs⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pattern (places : β → Place F.K) (X : Axes P F colors) (x : ℂ) : (i : β) → Res (places i) :=
  fun i => (X (i,false)).residue (places i) x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem test (a : Bed P U V I G C H K Q Z) (r : JointRoom (system places h) K Q Z B M k m)
    (hx : ∀ j, (X j).Normal (places j.1) U V)
    (hc : ∀ i, (Ideal.absNorm (places i).asIdeal : ℝ) ≤ B)
    (ht : ∀ i ∈ I, ∃ Y : Axes P F colors, ∀ j, (Y j).units (places j.1) (G i)) :
    (∏ i, (prime (places i):ℝ)) ≤ M^9204 * (U.image (pattern places X)).card := by
  have hh := (joint (H := H) h a.side₁ a.side₂ hx hc ht).test a r
  have he : ((U.image (initials _ (levels h X))).card:ℝ) ≤ (U.image (pattern places X)).card := by
    rw [← mul_one (((U.image (pattern places X)).card):ℝ)]
    apply Spatial.image_by _ le_rfl (by norm_num)
    intro D hd eq
    have : (D.image (initials _ (levels h X))).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx' y hy'
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hy'
      funext i
      exact ((hx (i,false)).bounded.labels_iff (mem_union_left _ (hd hu))
        (mem_union_left _ (hd hv))).mpr (congrFun (eq _ hu _ hv) i)
    exact_mod_cast this
  have hm := r.mpos
  have hl := hh.trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [Digits.moduli,Nat.cast_prod] at hl
  exact hl

end Axes

end Erdos89.FinitePlace

end
end
