import Mathlib
import Conjectures.Erdos.P89.ScalarTest

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- DoubleDigit -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

structure Digits (β : Type) where
  G : β → Type
  R : β → Type
  [group : ∀ i, AddCommGroup (G i)]
  [field : ∀ i, Field (R i)]
  p : β → ℕ
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p
  [char : ∀ i, CharP (R i) (p i)]
  step : ∀ i, G i →+ G i
  digit : ∀ i, G i → R i
  zero : ∀ i, digit i 0 = 0
  add : ∀ i x y, step i x = 0 → step i y = 0 → digit i (x+y) = digit i x + digit i y
  faithful : ∀ i x, step i x = 0 → digit i x = 0 → x = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance (d : Digits β) (i : β) : AddCommGroup (d.G i) := d.group i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance (d : Digits β) (i : β) : Field (d.R i) := d.field i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance (d : Digits β) (i : β) : CharP (d.R i) (d.p i) := d.char i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Digits.Space (d : Digits β) := (j : β × Bool) → d.G j.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Digits.Scalars (d : Digits β) := (j : β × Bool) → d.R j.1

namespace Digits
variable (d : Digits β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def moduli (J : Finset β) : ℕ := ∏ i ∈ J, d.p i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem moduli_pos (J : Finset β) : 0 < d.moduli J :=
  prod_pos (fun i _ => (d.prime i).pos)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem moduli_le {I J : Finset β} (h : I ⊆ J) : d.moduli I ≤ d.moduli J :=
  prod_le_prod_of_subset_of_one_le' h (fun i _ _ => (d.prime i).pos)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem read_mul (i : β) {x : d.G i} (hx : d.step i x = 0) (n : ℕ) :
    d.digit i (n • x) = n * d.digit i x := by
  induction n with
  | zero => rw [zero_smul,d.zero,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [succ_nsmul,d.add _ _ _ (by rw [map_nsmul,hx,smul_zero]) hx,ih,Nat.cast_succ,add_mul,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem read_sub (i : β) {x y : d.G i} (hx : d.step i x = 0) (hy : d.step i y = 0) :
    d.digit i (x-y) = d.digit i x - d.digit i y := by
  rw [eq_sub_iff_add_eq,← d.add _ _ _ (by rw [map_sub,hx,hy,sub_self]) hy,sub_add_cancel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem equal (i : β) {x y : d.G i} (hx : d.step i x = 0) (hy : d.step i y = 0) :
    d.digit i x = d.digit i y ↔ x = y := by
  constructor
  · intro e
    exact sub_eq_zero.mp (d.faithful _ _ (by rw [map_sub,hx,hy,sub_self])
      (by rw [d.read_sub i hx hy,e,sub_self]))
  exact congrArg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem order (i : β) : primeOrder (d.step i) (d.p i) := by
  intro x hx hn a b ha hb he
  have e := congrArg (d.digit i) he
  rw [d.read_mul _ hx,d.read_mul _ hx] at e
  exact CharP.natCast_injOn_Iio (d.R i) (d.p i) (show a < d.p i from ha)
    (show b < d.p i from hb) (mul_right_cancel₀ (fun h => hn (d.faithful _ _ hx h)) e)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cut (S : β × Bool → Prop) (e : β × Bool → ℕ) : d.Space →+ d.Space where
  toFun x j := if S j then drop (d.step j.1) (e j) (x j) else 0
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp [ite_add_ite]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def atFirst (e : β × Bool → ℕ) (J : Finset β) :=
  d.cut (fun j => j.1 ∈ J ∧ j.2 = false) (fun j => e j - 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def child (e : β × Bool → ℕ) (J : Finset β) :=
  d.cut (fun j => j.1 ∈ J) e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def parent (e : β × Bool → ℕ) (J : Finset β) :=
  d.cut (fun j => j.1 ∈ J) (fun j => e j+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem child_refines (e : β × Bool → ℕ) (J : Finset β) :
    refines (d.child e J) (d.parent e J) := by
  intro x y h
  ext j
  have he := congrFun h j
  by_cases hj : j.1 ∈ J
  · simp [child,parent,cut,hj,drop_succ] at he ⊢
    rw [he]
  simp [parent,cut,hj]

end Digits

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

open Erdos89.Local.Digits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bottom (d : Digits β) (x : d.Space) := ∀ j, d.step j.1 (x j) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def reciprocal (d : Digits β) (v : d.Scalars) := ∀ i, v (i,false) * v (i,true) = 1

structure Diagonal (d : Digits β) (φ : d.Space ≃+ d.Space) (v : d.Scalars) : Prop where
  all : ∀ S e, commutes (d.cut S e) φ
  unit : ∀ j, v j ≠ 0
  digit : ∀ x, bottom d x → ∀ j, d.digit j.1 (φ x j) = v j * d.digit j.1 (x j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Diagonal.bottom_iff (h : Diagonal d φ v) :
    bottom d (φ x) ↔ bottom d x := by
  have hh (x : d.Space) : d.cut (fun _ => True) (fun _ => 1) x = 0 ↔ bottom d x := by
    rw [funext_iff]
    simp only [cut,AddMonoidHom.coe_mk,ZeroHom.coe_mk,if_true,Pi.zero_apply,bottom]
    rfl
  rw [← hh,← hh,h.all,φ.map_eq_zero_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Diagonal.relative (h : Diagonal d φ v) (h' : Diagonal d ψ w) :
    Diagonal d (Local.relative φ ψ) (w/v) := by
  have he : ∀ x, φ (Local.relative φ ψ x) = ψ x := fun x => φ.apply_symm_apply _
  constructor
  · intro T e x
    apply φ.injective
    rw [← h.all,he,he,h'.all]
  · exact fun j => div_ne_zero (h'.unit j) (h.unit j)
  · intro x hx j
    have h₀ : bottom d (Local.relative φ ψ x) :=
      h.bottom_iff.mp (by rw [he]; exact h'.bottom_iff.mpr hx)
    have h₁ := h.digit _ h₀ j
    rw [he,h'.digit _ hx] at h₁
    rw [Pi.div_apply,div_mul_eq_mul_div,eq_div_iff (h.unit j),mul_comm]
    exact h₁.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem reciprocal_of_pair (h : Diagonal d φ v) (h' : Diagonal d ψ w)
    (he : ∀ i, v (i,false) * v (i,true) = w (i,false) * w (i,true)) :
    reciprocal d (w/v) := by
  intro i
  simp only [Pi.div_apply,div_mul_div_comm,he]
  exact div_self (mul_ne_zero (h'.unit _) (h'.unit _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bottom.of_parent (hx : d.parent e J x = 0) : bottom d (d.child e J x) := by
  intro j
  have hh := congrFun hx j
  by_cases hj : j.1 ∈ J
  · simpa [parent,child,cut,hj,drop_succ] using hh
  simp [child,cut,hj]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bottom.eq (hx : bottom d x) (hy : bottom d y)
    (he : ∀ j, d.digit j.1 (x j) = d.digit j.1 (y j)) : x = y :=
  funext fun j => (d.equal _ (hx j) (hy j)).mp (he j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Diagonal.agree (h : Diagonal d φ v) (h' : Diagonal d ψ w)
    (he : ∀ i ∈ J, ∀ t, v (i,t) = w (i,t)) (e) :
    agrees (d.parent e J) (d.child e J) φ ψ := by
  intro x hx
  have he' := bottom.of_parent hx
  have h₀ := h.bottom_iff.mpr he'
  have h₁ := h'.bottom_iff.mpr he'
  have hu : φ (d.child e J x) = ψ (d.child e J x) := by
    apply h₀.eq h₁
    rintro ⟨i,t⟩
    rw [h.digit _ he',h'.digit _ he']
    by_cases hi : i ∈ J
    · rw [he _ hi]
    · simp [child,cut,hi,d.zero]
  unfold child at *
  rw [h.all,h'.all,hu]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem reciprocal.both (hv : reciprocal d v) (hw : reciprocal d w)
    (he : ∀ i ∈ J, v (i,false) = w (i,false)) :
    ∀ i ∈ J, ∀ t, v (i,t) = w (i,t) := by
  intro i hi t
  cases t
  · exact he _ hi
  have hn : w (i,false) ≠ 0 := left_ne_zero_of_mul_eq_one (hw i)
  exact mul_left_cancel₀ hn (by rw [← he i hi,hv,he i hi,hw])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Diagonal.permit (h : Diagonal d φ v) (e) (J : Finset β) :
    keeps φ (d.parent e J) ∧ keeps φ (d.child e J) :=
  ⟨(h.all _ _).keeps,(h.all _ _).keeps⟩

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

open Erdos89.Local.Digits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def baseDigit (d : Digits β) (e : β × Bool → ℕ) (x : d.Space) (i : β) :=
  d.digit i (drop (d.step i) (e (i,false) - 1) (x (i,false)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ground (d : Digits β) (e : β × Bool → ℕ) (x : d.Space) :=
  ∀ i, d.step i (drop (d.step i) (e (i,false)-1) (x (i,false))) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ground.bottom (hx : ground d e x) (J : Finset β) :
    Local.bottom d (d.atFirst e J x) := by
  rintro ⟨i,t⟩
  by_cases h : i ∈ J ∧ t = false
  · obtain ⟨hi,rfl⟩ := h
    simpa [atFirst,cut,hi] using hx i
  · simp [atFirst,cut,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem base_eq {i : β} (hi : i ∈ J) (e : β × Bool → ℕ) (x : d.Space) :
    d.digit i (d.atFirst e J x (i,false)) = baseDigit d e x i := by
  simp [atFirst,cut,baseDigit,hi]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ground.proj (hx : ground d e x) (hy : ground d e y) :
    d.atFirst e J x = d.atFirst e J y ↔
    ∀ i ∈ J, baseDigit d e x i = baseDigit d e y i := by
  constructor
  · intro h i hi
    rw [← base_eq hi,← base_eq hi,h]
  · intro h
    apply (hx.bottom J).eq (hy.bottom J)
    rintro ⟨i,t⟩
    by_cases h' : i ∈ J ∧ t = false
    · obtain ⟨hi,rfl⟩ := h'
      exact (base_eq hi _ _).trans ((h i hi).trans (base_eq hi _ _).symm)
    · simp [atFirst,cut,h']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Diagonal.read (h : Diagonal d φ v) (hx : ground d e x) (hy : ground d e y)
    {i : β} (hi : i ∈ J) :
    d.digit i (d.atFirst e J (x-φ y) (i,false)) =
      baseDigit d e x i - v (i,false)*baseDigit d e y i := by
  have hu := h.bottom_iff.mpr (hy.bottom J)
  have he : d.atFirst e J (φ y) = φ (d.atFirst e J y) := h.all _ _ _
  rw [map_sub,he,Pi.sub_apply,d.read_sub i (hx.bottom J (i,false)) (hu (i,false)),
    h.digit _ (hy.bottom J) (i,false),base_eq hi,base_eq hi]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sameOn (d : Digits β) (f : Comparison → d.Scalars) (J : Finset β)
    (z w : Comparison) := ∀ i ∈ J, f z (i,false) = f w (i,false)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def vanishSet (d : Digits β) (e : β × Bool → ℕ) (J : Finset β) (w : d.Space × d.Space) :=
  J.filter fun i => baseDigit d e w.1 i = baseDigit d e w.2 i

variable {f : Comparison → d.Scalars} {r : Comparison → d.Space ≃+ d.Space}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem collide_eq (hh : ∀ z ∈ S, Diagonal d (r z) (f z)) (ht : ∀ x ∈ T, ground d e x)
    {z} (hz : z ∈ tuples S T (d.atFirst e J) r) {i} (hi : i ∈ J) :
    baseDigit d e z.2.1.1 i - baseDigit d e z.2.1.2 i =
      f z.1 (i,false)*(baseDigit d e z.2.2.1 i - baseDigit d e z.2.2.2 i) := by
  obtain ⟨hm,he⟩ := mem_filter.mp hz
  simp only [mem_product] at hm
  have h := hh _ hm.1
  have h₀ := congrArg (fun x : d.Space => d.digit i (x (i,false))) he
  rw [h.read (ht _ hm.2.1.1) (ht _ hm.2.2.1) hi,h.read (ht _ hm.2.1.2) (ht _ hm.2.2.2) hi] at h₀
  linear_combination h₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem split_proj (hh : ∀ z ∈ S, Diagonal d (r z) (f z))
    (ht : ∀ x ∈ T, ground d e x) (J : Finset β) :
    Nonempty (SplitCollision S T r (d.atFirst e) (sameOn d f) J) := by
  refine ⟨⟨vanishSet d e J,fun _ => filter_subset ..,?_,?_⟩⟩
  · intro z hz
    have hm := (mem_filter.mp hz).1
    simp only [mem_product] at hm
    refine ⟨mem_filter.mpr ⟨mem_product.mpr hm.2.1,
        ((ht _ hm.2.1.1).proj (ht _ hm.2.1.2)).mpr ?_⟩,
      mem_filter.mpr ⟨mem_product.mpr hm.2.2,
        ((ht _ hm.2.2.1).proj (ht _ hm.2.2.2)).mpr (fun _ hi => (mem_filter.mp hi).2)⟩⟩
    intro i hi
    obtain ⟨hi',he⟩ := mem_filter.mp hi
    exact sub_eq_zero.mp ((collide_eq hh ht hz hi').trans (by rw [he,sub_self,mul_zero]))
  · intro z hz w hw he i hi
    obtain ⟨hi',hn⟩ := mem_sdiff.mp hi
    have hn' : baseDigit d e z.2.2.1 i - baseDigit d e z.2.2.2 i ≠ 0 :=
      sub_ne_zero.mpr fun h => hn (mem_filter.mpr ⟨hi',h⟩)
    have hw' := collide_eq hh ht hw hi'
    rw [← he] at hw'
    exact mul_right_cancel₀ hn' ((collide_eq hh ht hz hi').symm.trans hw')

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

namespace Digits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Word (d : Digits β) (J : Finset β) := (i : J) → Fin (d.p i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem word_count (d : Digits β) (J : Finset β) : Fintype.card (d.Word J) = d.moduli J := by
  simp only [Word,Fintype.card_pi,Fintype.card_fin,moduli]
  exact (prod_subtype J (p:=fun i => i ∈ J) (by simp) d.p).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def coef (d : Digits β) {J : Finset β} (c : d.Word J) (i : J) :=
  (c i).val * d.moduli (J.erase i.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coef_lt (d : Digits β) {J : Finset β} (c : d.Word J) (i : J) :
    d.coef c i < d.moduli J :=
  (Nat.mul_lt_mul_of_pos_right (c i).isLt (d.moduli_pos _)).trans_eq (mul_prod_erase J d.p i.property)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coef_away (d : Digits β) {J : Finset β} (c : d.Word J) {i j : J} (hne : j ≠ i) :
    (d.coef c j : d.R i) = 0 := by
  rw [CharP.cast_eq_zero_iff _ (d.p i)]
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem d.p (mem_erase.mpr
    ⟨fun h => hne (Subtype.ext h.symm),i.property⟩)) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coef_here (d : Digits β) {J : Finset β} {c c' : d.Word J} {i : J}
    (he : (d.coef c i : d.R i) = d.coef c' i) : c i = c' i := by
  have hp : (d.moduli (J.erase i.val) : d.R i) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ (d.p i),moduli,
      (Nat.prime_iff.mp (d.prime i)).dvd_finsetProd_iff]
    rintro ⟨a,ha,h⟩
    exact (mem_erase.mp ha).1
      (d.inj ((Nat.prime_dvd_prime_iff_eq (d.prime _) (d.prime _)).mp h).symm)
  unfold coef at he
  rw [Nat.cast_mul,Nat.cast_mul] at he
  exact Fin.ext (CharP.natCast_injOn_Iio (d.R i) (d.p i) (show (c i).val < _ from (c i).isLt)
    (show (c' i).val < _ from (c' i).isLt) (mul_right_cancel₀ hp he))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def wordSum (d : Digits β) {J : Finset β} (u : β → d.Space) (c : d.Word J) : d.Space :=
  ∑ i : J, d.coef c i • u i

variable {u : β → d.Space}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem read_sum (d : Digits β) {e : β × Bool → ℕ} {J : Finset β} {u : β → d.Space}
    (hc : ∀ i, d.parent e J (u i) = 0)
    (c : d.Word J) (i : J) (t : Bool) :
    d.child e J (d.wordSum u c) (i,t) = d.coef c i • d.child e J (u i) (i,t) := by
  rw [wordSum,map_sum,Finset.sum_apply,sum_eq_single_of_mem i (mem_univ _)]
  · rw [map_nsmul,Pi.smul_apply]
  · intro j _ hj
    rw [map_nsmul,Pi.smul_apply]
    have hh : d.step i (d.child e J (u j) (i,t)) = 0 := bottom.of_parent (hc j) (i,t)
    apply d.faithful i
    · rw [map_nsmul,hh,smul_zero]
    rw [d.read_mul _ hh,d.coef_away c hj,zero_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sum_parent (d : Digits β) {e : β × Bool → ℕ} {J : Finset β} {u : β → d.Space}
    (hc : ∀ i, d.parent e J (u i) = 0) (c : d.Word J) :
    d.parent e J (d.wordSum u c) = 0 := by
  simp only [wordSum,map_sum,map_nsmul,hc,smul_zero,sum_const_zero]

end Digits

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def killed (d : Digits β) (e : β × Bool → ℕ) (E : Finset d.Space) :=
  ∀ x ∈ E-E, ∀ j, drop (d.step j.1) (e j + 1) (x j) = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def lit (d : Digits β) (e : β × Bool → ℕ) (x : d.Space) (j : β × Bool) :=
  drop (d.step j.1) (e j) (x j) ≠ 0

structure Directions (d : Digits β) (e : β × Bool → ℕ) (E : Finset d.Space) : Prop where
  killed : Local.killed d e E
  active : ∀ j, ∃ x ∈ E-E, lit d e x j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Directions.both (h : Directions d e E) (i : β) :
    ∃ x ∈ E-E, ∃ y ∈ E-E, ∀ t, lit d e (x+y) (i,t) := by
  obtain ⟨x,hx,he⟩ := h.active (i,false)
  obtain ⟨y,hy,hf⟩ := h.active (i,true)
  have h₀ : 0 ∈ E-E := by
    obtain ⟨a,ha,-⟩ := mem_sub.mp hx
    exact mem_sub.mpr ⟨a,ha,a,ha,sub_self _⟩
  by_cases hh : lit d e x (i,true)
  · exact ⟨x,hx,0,h₀,by rw [add_zero]; rintro (_|_) <;> assumption⟩
  by_cases hh' : lit d e y (i,false)
  · exact ⟨y,hy,0,h₀,by rw [add_zero]; rintro (_|_) <;> assumption⟩
  refine ⟨x,hx,y,hy,?_⟩
  unfold lit at *
  simp only [not_not,ne_eq] at hh hh'
  rintro (_|_) <;> simp only [Pi.add_apply,map_add,hh,hh',add_zero,zero_add] <;> assumption

structure Increments (d : Digits β) (T : Finset d.Space) (e : β × Bool → ℕ)
    (J : Finset β) where
  seq : d.Word J → d.Space
  into : ∀ c, seq c ∈ block T
  zero : ∀ c, d.parent e J (seq c) = 0
  base : (i : J) → Bool → d.R i
  nonzero : ∀ i t, base i t ≠ 0
  read : ∀ c (i : J) t, d.digit i (d.child e J (seq c) (i,t)) = (d.coef c i:d.R i)*base i t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem word_in_block {u v : β → d.Space} (hu : ∀ i, u i ∈ E-E) (hv : ∀ i, v i ∈ E-E)
    (ht : T.Nonempty) (hl : Additive.steps T (Additive.halo T) E (Additive.tolerance m) m)
    (hm : 1 ≤ m) (hj : 2*J.card ≤ m) (hp : d.moduli J ≤ 2^m)
    (c : d.Word J) :
    d.wordSum (fun i => u i + v i) c ∈ block T := by
  let f := fun z : J × Bool => if z.2 then v z.1 else u z.1
  have he := hl.long ht hm (I:=univ) (g:=f) (c:=fun z => d.coef c z.1)
    (by simp [Fintype.card_prod]; omega)
    (fun z _ => by unfold f; split; exact hv _; exact hu _)
    (fun z _ => (d.coef_lt c z.1).trans_le hp)
  rw [Fintype.sum_prod_type] at he
  simpa [block,Digits.wordSum,f,Fintype.sum_bool,smul_add,add_comm] using he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Directions.increments (h : Directions d e E)
    (ht : T.Nonempty) (hl : Additive.steps T (Additive.halo T) E (Additive.tolerance m) m)
    (hm : 1 ≤ m) (hj : 2*J.card ≤ m) (hp : d.moduli J ≤ 2^m) :
    Nonempty (Increments d T e J) := by
  choose u hu v hv he using h.both
  let w := fun i => u i + v i
  have h₀ (i) : d.parent e J (w i) = 0 := by
    ext j
    dsimp [w,Digits.parent,Digits.cut]
    split
    · rw [map_add,h.killed _ (hu _),h.killed _ (hv _),zero_add]
    · rfl
  let b := fun (i : J) (t : Bool) => d.digit i (d.child e J (w i) (i,t))
  refine ⟨⟨d.wordSum w,word_in_block hu hv ht hl hm hj hp,d.sum_parent h₀,b,?_,?_⟩⟩
  · intro i t hz
    have hh := d.faithful i _ (bottom.of_parent (h₀ i) (i,t)) hz
    have hx := he i t
    apply hx
    simpa [Digits.child,Digits.cut,i.property,w] using hh
  · intro c i t
    rw [d.read_sum h₀]
    exact d.read_mul _ (bottom.of_parent (h₀ i) (i,t)) _

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {χ : ℂ → d.Space}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Increments.one (u : Increments d T e J)
    (c : Cloud P U χ T K M) : Burst T M (d.parent e J) (d.child e J) (d.moduli J) := by
  have he : Function.Injective (d.child e J ∘ u.seq) := by
    intro x y h
    change d.child e J (u.seq x) = d.child e J (u.seq y) at h
    funext i
    have hh := u.read x i false
    rw [h,u.read] at hh
    exact d.coef_here (mul_right_cancel₀ (u.nonzero i false) hh.symm)
  refine ⟨d.child_refines e J,AddEquiv.refl _,c.mixed_one,univ.image u.seq,?_,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun x _ => block.subset c.nonempty _ (u.into x)
  · rw [card_image_of_injective _ (Function.Injective.of_comp he),card_univ,d.word_count]
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact u.zero y
  · intro x hx y hy h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [he h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem two_by_two {F : Type*} [Field F] {v w a b c f : F}
    (hne : v ≠ w) (h₁ : a+v*b = c+v*f) (h₂ : a+w*b = c+w*f) :
    a = c ∧ b = f := by
  have he : (v-w)*(b-f) = 0 := by linear_combination h₁-h₂
  have h := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne))
  exact ⟨add_right_cancel (h ▸ h₁ : a+v*f = c+v*f),h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Increments.combo (u : Increments d T e J) (φ : d.Space ≃+ d.Space)
    (z : d.Word J × d.Word J) := u.seq z.1 + φ (u.seq z.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Increments.read_combo (u : Increments d T e J)
    (h : Diagonal d φ v) (z : d.Word J × d.Word J) (i : J) (t : Bool) :
    d.digit i (d.child e J (u.combo φ z) (i,t)) =
    ((d.coef z.1 i : d.R i) + v (i,t)*(d.coef z.2 i : d.R i)) * u.base i t := by
  have h₀ := bottom.of_parent (u.zero z.1)
  have h₁ := bottom.of_parent (u.zero z.2)
  have h₂ : d.child e J (φ (u.seq z.2)) = φ (d.child e J (u.seq z.2)) := h.all _ _ _
  rw [combo,map_add,h₂,Pi.add_apply,d.add i _ _ (h₀ (i,t)) (h.bottom_iff.mpr h₁ (i,t)),
    h.digit _ h₁ (i,t),u.read,u.read,add_mul,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Increments.two (u : Increments d T e J) (h : Diagonal d φ v)
    (h₀ : Mixed T M φ) (h₁ : ∀ i ∈ J, v (i,false) ≠ v (i,true)) :
    Burst T M (d.parent e J) (d.child e J) ((d.moduli J:ℝ)^2) := by
  have he : Function.Injective (d.child e J ∘ u.combo φ) := by
    intro x y he
    change d.child e J (u.combo φ x) = d.child e J (u.combo φ y) at he
    have hh (i : J) (t : Bool) :
        (d.coef x.1 i : d.R i)+v (i,t)*d.coef x.2 i = (d.coef y.1 i : d.R i)+v (i,t)*d.coef y.2 i := by
      have hx := u.read_combo h x i t
      rw [he,u.read_combo h] at hx
      exact mul_right_cancel₀ (u.nonzero i t) hx.symm
    have h₃ (i : J) := two_by_two (h₁ i i.property) (hh i false) (hh i true)
    exact Prod.ext (funext fun i => d.coef_here (h₃ i).1) (funext fun i => d.coef_here (h₃ i).2)
  refine ⟨d.child_refines e J,φ,h₀,univ.image (u.combo φ),?_,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun z _ => add_mem_add (u.into z.1)
      (mem_image_of_mem _ (u.into z.2))
  · rw [card_image_of_injective _ (Function.Injective.of_comp he),card_univ,
      Fintype.card_prod,d.word_count,Nat.cast_mul,sq]
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [combo,map_add, u.zero,(h.permit e J).1 _ |>.mpr (u.zero z.2),add_zero]
  · intro x hx y hy h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [he h]

end Erdos89.Local

end
end


/- LowerProjection -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

open Erdos89.Local.Digits

structure Reading (d : Digits β) (P U : Finset ℂ) (X : ℂ → d.Space)
    (e : β × Bool → ℕ) (A : Finset Comparison) where
  Y : ℂ → d.Space
  act : Affine A X Y
  coeff : Motion → d.Scalars
  diag : ∀ g ∈ A.image ofPair, Diagonal d (act.linear g) (coeff g)
  pair : ∀ z ∈ A, ∀ w ∈ A, ∀ i,
    coeff (ofPair z) (i,false) * coeff (ofPair z) (i,true) =
    coeff (ofPair w) (i,false) * coeff (ofPair w) (i,true)
  travel : transports (A.image ofPair) U P X Y act.linear
  under : ∀ z ∈ A, ground d e (X z.1.1) ∧ ground d e (X z.1.2)
  apart : ∀ z ∈ A, ∀ i, baseDigit d e (X z.1.1) i ≠ baseDigit d e (X z.1.2) i

namespace Reading
variable (a : Reading d P U X e A) {z₀ : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def turn (z₀ z : Comparison) :=
  relative (a.act.linear (ofPair z₀)) (a.act.linear (ofPair z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def angles (z₀ z : Comparison) := a.coeff (ofPair z)/a.coeff (ofPair z₀)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem unit (hz : z ∈ A) :
    Diagonal d (a.act.linear (ofPair z)) (a.coeff (ofPair z)) :=
  a.diag _ (mem_image_of_mem _ hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rel (h : z₀ ∈ A) (hz : z ∈ A) :
    Diagonal d (a.turn z₀ z) (a.angles z₀ z) := (a.unit h).relative (a.unit hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem opp (h : z₀ ∈ A) (hz : z ∈ A) : reciprocal d (a.angles z₀ z) :=
  reciprocal_of_pair (a.unit h) (a.unit hz) (a.pair _ h _ hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem agree {w} (h : z₀ ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (he : sameOn d (a.angles z₀) J z w) :
    ∀ i ∈ J, ∀ t, a.coeff (ofPair z) (i,t) = a.coeff (ofPair w) (i,t) := by
  intro i hi t
  have he' := reciprocal.both (a.opp h hz) (a.opp h hw) he i hi t
  exact (div_left_inj' ((a.unit h).unit (i,t))).mp he'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tag (J : Finset β) (g : Motion) : (i : J) → d.R i :=
  fun i => a.coeff g (i,false)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem agree_tag {w} (h : z₀ ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (he : a.tag J (ofPair z) = a.tag J (ofPair w)) :
    ∀ i ∈ J, ∀ t, a.coeff (ofPair z) (i,t) = a.coeff (ofPair w) (i,t) := by
  apply a.agree h hz hw
  intro i hi
  simp only [angles,Pi.div_apply]
  rw [show a.coeff (ofPair z) (i,false) = a.coeff (ofPair w) (i,false) from
    congrFun he ⟨i,hi⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def project (J : Finset β) :
    Affine A ((d.atFirst e J) ∘ X) ((d.atFirst e J) ∘ a.Y) where
  linear := a.act.linear
  shift := (d.atFirst e J) ∘ a.act.shift
  first := by
    intro z hz
    have h : commutes (d.atFirst e J) (a.act.linear (ofPair z)) := (a.unit hz).all _ _
    simp only [Function.comp_apply,a.act.first _ hz,map_add,h _]
  last := by
    intro z hz
    have h : commutes (d.atFirst e J) (a.act.linear (ofPair z)) := (a.unit hz).all _ _
    simp only [Function.comp_apply,a.act.last _ hz,map_add,h _]
  across := by
    intro z hz
    have h : commutes (d.atFirst e J) (a.act.linear (ofPair z)) := (a.unit hz).all _ _
    simp only [Function.comp_apply,a.act.across _ hz,map_add,map_neg,h _]
  cross := by
    intro z hz
    have h : commutes (d.atFirst e J) (a.act.linear (ofPair z)) := (a.unit hz).all _ _
    simp only [Function.comp_apply,a.act.cross _ hz,map_add,map_neg,h _]
  same := a.act.same

end Reading

namespace Reading
variable (a : Reading d P U X e A)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem determined (J : Finset β) :
    Local.determined A ((d.atFirst e J) ∘ X) ((d.atFirst e J) ∘ a.Y) (a.tag J) := by
  intro z hz w hw h₁ h₂ h₃ h₄
  let p := d.atFirst e J
  let l := p (X z.1.1) - p (X z.1.2)
  have eq : a.act.linear (ofPair z) l = a.act.linear (ofPair w) l := by
    let f := a.project J
    change f.linear (ofPair z) (((d.atFirst e J) ∘ X) z.1.1 -
      ((d.atFirst e J) ∘ X) z.1.2) =
      f.linear (ofPair w) (((d.atFirst e J) ∘ X) z.1.1 - ((d.atFirst e J) ∘ X) z.1.2)
    have h := congrArg₂ (· - ·) h₃ h₄
    rw [f.first _ hz, f.last _ hz, f.first _ hw, f.last _ hw, h₁,h₂, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at h
    rw [map_sub,map_sub,h₁,h₂]
    exact h
  obtain ⟨hu,hv⟩ := a.under _ hz
  have hl : bottom d l := by
    intro j
    change d.step j.1 (p (X z.1.1) j - p (X z.1.2) j) = 0
    rw [map_sub,hu.bottom J j,hv.bottom J j,sub_self]
  funext i
  have hn : d.digit i (l (i,false)) ≠ 0 := by
    change d.digit i (p (X z.1.1) (i,false) - p (X z.1.2) (i,false)) ≠ 0
    dsimp only [p]
    rw [d.read_sub i (hu.bottom J (i,false)) (hv.bottom J (i,false)), base_eq i.property,base_eq i.property]
    exact sub_ne_zero.mpr (a.apart _ hz i)
  apply mul_right_cancel₀ hn
  exact ((a.unit hz).digit l hl (i,false)).symm.trans
    ((congrArg (fun x : d.Space => d.digit i (x (i,false))) eq).trans
      ((a.unit hw).digit l hl (i,false)))

variable {a : Reading d P (U ∪ V) X e A} {j : β × Bool → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cost (a : Reading d P (U ∪ V) X e A) (r : Bed P U V I F C H K Q Z)
    (c : Chosen P U V U' V' K Z M B H k m X T E R) (g : Good P H A)
    (hf : ∀ z ∈ A, z.1 ∈ U' ×ˢ V') (hs : S ⊆ A)
    (b : Burst T M (d.parent j J) (d.child j J) (N^2)) (hn : 0 < N) (hn' : N ≤ B)
    (he : ∀ z ∈ S, ∀ w ∈ S, ∀ i ∈ J, ∀ t,
      a.coeff (ofPair z) (i,t) = a.coeff (ofPair w) (i,t)) :
    (S.card : ℝ) * N ≤ 256 * M^21 * scale P C := by
  have hsub := image_mono (f := ofPair) hs
  refine b.cost r.toRegular (g.mono hs) c.cloud ?_ (a.travel.mono hsub
    (union_subset_union c.sub₁ c.sub₂) (Subset.refl _)) ?_ hn (c.scale.cutoff r hn') ?_
  · intro z hz
    obtain ⟨hz₁,hz₂⟩ := mem_product.mp (hf _ (hs hz))
    exact mem_product.mpr ⟨mem_union_left _ hz₁, mem_union_right _ hz₂⟩
  · exact ⟨fun g hg => ((a.diag _ (hsub hg)).permit _ _).1,
           fun g hg => ((a.diag _ (hsub hg)).permit _ _).2⟩
  · intro z hz w hw
    exact (a.unit (hs hz)).agree (a.unit (hs hw)) (he z hz w hw) _

end Reading

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

structure Trial (d : Digits β) (P U V U' V' : Finset ℂ) (I : Finset α)
    (F : α → Finset Segment) (C H K Q Z B M : ℝ) (k m : ℕ)
    (X : ℂ → d.Space) (e j : β × Bool → ℕ) (T E : Finset d.Space) (R : ℝ) : Prop where
  bed : Bed P U V I F C H K Q Z
  chosen : Chosen P U V U' V' K Z M B H k m X T E R
  size : 2 * Fintype.card β ≤ m
  signs : (4:ℝ) ^ Fintype.card β ≤ M
  primes : d.moduli univ ≤ 2 ^ m
  dirs : Directions d j E
  under : ∀ x ∈ T, ground d e x
  read : ∀ i ∈ I, ∀ A, Both P H A → (∀ z ∈ A, z.1 ∈ U' ×ˢ V') →
    (∀ z ∈ A, z.2 ∈ F i) → Nonempty (Reading d P (U ∪ V) X e A)

namespace Digits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def value (d : Digits β) (J : Finset β) := (d.moduli J : ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem val_pos (d : Digits β) (J : Finset β) : 0 < d.value J :=
  Nat.cast_pos.mpr (d.moduli_pos _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem val_mono (d : Digits β) (hj : J ⊆ L) : d.value J ≤ d.value L :=
  Nat.cast_le.mpr (d.moduli_le hj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem val_mul (d : Digits β) (hj : J ⊆ L) :
    d.value (L \ J) * d.value J = d.value L := by
  unfold value moduli
  rw [← Nat.cast_mul,prod_sdiff hj]

end Digits

namespace Trial

variable (t : Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)

include t
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inc (J : Finset β) : Nonempty (Increments d T j J) :=
  t.dirs.increments t.chosen.cloud.nonempty t.chosen.long t.chosen.scale.pos
    ((Nat.mul_le_mul_left _ (card_le_univ J)).trans t.size)
    ((d.moduli_le (subset_univ _)).trans t.primes)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem top (J : Finset β) : d.value J ≤ B := by
  apply (d.val_mono (subset_univ J)).trans
  apply le_trans _ t.chosen.scale.spanSmall
  unfold Digits.value
  exact_mod_cast t.primes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem single (a : Reading d P (U ∪ V) X e A) (g : Good P H A)
    (hf : ∀ z ∈ A, z.1 ∈ U' ×ˢ V') (hs : S ⊆ A)
    (he : ∀ z ∈ S, ∀ w ∈ S, ∀ i ∈ J, ∀ b,
      a.coeff (ofPair z) (i,b) = a.coeff (ofPair w) (i,b))
    (hn : 0 < N) (hn' : N^2 ≤ d.value J) :
    (S.card : ℝ) ≤ 256 * M^21 * scale P C / N := by
  have h := d.val_pos J
  have h' : 1 ≤ d.value J := by
    unfold Digits.value
    have hc : 1 ≤ d.moduli J := d.moduli_pos J
    exact_mod_cast hc
  have hl : N ≤ √(d.value J) := (Real.le_sqrt hn.le h.le).mpr hn'
  apply (le_div_iff₀ hn).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  obtain ⟨u⟩ := t.inc J
  refine a.cost t.bed t.chosen g hf hs (j := j) (J := J) ?_ (by positivity) ?_ he
  · rw [sq_sqrt h.le]
    exact u.one t.chosen.cloud
  · exact (sqrt_le_iff.mpr ⟨h.le,le_self_pow₀ h' (by decide)⟩).trans (t.top J)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tags (a : Reading d P (U ∪ V) X e A) (g : Good P H A)
    (hf : ∀ z ∈ A, z.1 ∈ U' ×ˢ V') (hs : S ⊆ A)
    (he : ∀ z ∈ S, ∀ w ∈ S, a.tag J (ofPair z) = a.tag J (ofPair w))
    (hn : 0 < N) (hn' : N^2 ≤ d.value J) :
    (S.card : ℝ) ≤ 256 * M^21 * scale P C / N :=
  t.single a g hf hs (fun _ hz _ hw => a.agree_tag (hs hz) (hs hz) (hs hw) (he _ hz _ hw))
    hn hn'

end Trial

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def defects (d : Digits β) (v : d.Scalars) : Finset β :=
  univ.filter fun i => v (i,false) = v (i,true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def signsAt (d : Digits β) (v : d.Scalars) : β → Bool :=
  fun i => decide (v (i,false) = 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem def_sq (hr : reciprocal d v) {i} (hi : i ∈ defects d v) :
    v (i,false) = 1 ∨ v (i,false) = -1 := by
  apply sq_eq_one_iff.mp
  rw [sq]
  exact ((congrArg (v (i,false) * ·) (mem_filter.mp hi).2)).trans (hr i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem def_sign (hv : reciprocal d v) (hw : reciprocal d w) (h : defects d v = defects d w)
    (he : signsAt d v = signsAt d w) {i} (hi : i ∈ defects d v) :
    v (i,false) = w (i,false) := by
  have hh : v (i,false) = 1 ↔ w (i,false) = 1 := by
    simpa [signsAt] using congrFun he i
  by_cases h₁ : v (i,false) = 1
  · exact h₁.trans (hh.mp h₁).symm
  exact ((def_sq hv hi).resolve_left h₁).trans
    ((def_sq hw (h ▸ hi)).resolve_left (mt hh.mpr h₁)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem defect_arith {s r : ℝ} (hm : 1024 ≤ M) (hs : 0 ≤ s)
    (h : s < M * r) : M * (256*M^21*s/M^30) < r := by
  have hp : 0 < M := by linarith
  apply lt_of_mul_lt_mul_left _ hp.le
  apply lt_of_le_of_lt _ h
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hh : 256*M^23 ≤ M^30 := calc
    _ ≤ M*M^23 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = M^24 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  linarith only [mul_le_mul_of_nonneg_right hh hs]

namespace Trial

variable (t : Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem split (a : Reading d P (U ∪ V) X e A) (g : Good P H A)
    (hf : ∀ z ∈ A, z.1 ∈ U' ×ˢ V') (h₀ : z₀ ∈ A) (hs : S ⊆ A)
    (ha : scale P C < M * S.card) :
    ∃ z ∈ S, d.value (defects d (a.angles z₀ z)) ≤ M^60 := by
  by_contra! hh
  let B₀ := (univ : Finset β).powerset ×ˢ (univ : Finset (β → Bool))
  let key (z : Comparison) := (defects d (a.angles z₀ z),signsAt d (a.angles z₀ z))
  have hc : (B₀.card : ℝ) ≤ M := by
    unfold B₀
    rw [card_product, card_powerset,card_univ,card_univ,Fintype.card_fun,Fintype.card_bool,
      ← mul_pow]
    norm_num
    exact t.signs
  have hp := t.chosen.scale.mpos
  have hn := scale_nn P t.bed.pos
  apply (defect_arith t.chosen.scale.huge hn ha).not_ge
  refine le_trans (cover_cost (I := B₀) (fun i z => key z = i)
    (fun z _ => ⟨key z,mem_product.mpr ⟨mem_powerset.mpr (subset_univ _),mem_univ _⟩,rfl⟩) ?_)
    (mul_le_mul_of_nonneg_right hc (by positivity))
  intro i hi D hd he
  rcases D.eq_empty_or_nonempty with rfl|⟨z,hz⟩
  · simp only [card_empty,Nat.cast_zero]; positivity
  have hs₁ := hd.trans hs
  apply t.single a g hf hs₁ (J := defects d (a.angles z₀ z)) _ (by positivity)
  · rw [← pow_mul]
    exact (hh z (hd hz)).le
  intro x hx y hy
  have hk := (he x hx).trans (he y hy).symm
  apply a.agree h₀ (hs₁ hx) (hs₁ hy)
  intro j' hj'
  apply def_sign (a.opp h₀ (hs₁ hx)) (a.opp h₀ (hs₁ hy)) (congrArg Prod.fst hk)
    (congrArg Prod.snd hk)
  exact (show defects d (a.angles z₀ z) = defects d (a.angles z₀ x)
    from congrArg Prod.fst ((he z hz).trans (he x hx).symm)) ▸ hj'

end Trial

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem val_sdiff (d : Digits β) (J L : Finset β) : d.value J ≤ d.value (J \ L) * d.value L := by
  calc
    _ = d.value (J \ (J ∩ L)) * d.value (J ∩ L) := (d.val_mul inter_subset_left).symm
    _ ≤ _ := by
      rw [show J \ (J ∩ L) = J \ L by ext; simp]
      exact mul_le_mul_of_nonneg_left (d.val_mono inter_subset_right) (d.val_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem atom_arith {s r : ℝ} (hm : 1024 ≤ M) (hs : 0 ≤ r) (h : s < M * r) :
    256*M^21*s*M^60 ≤ M^200*r := by
  have hp : 0 < M := by linarith
  calc
    _ ≤ M*M^21*(M*r)*M^60 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left h.le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
          (by positivity)) (by positivity))
    _ = M^83*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by decide)) hs

namespace Trial

variable (t : Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem law (a : Reading d P (U ∪ V) X e A) (g : Good P H A)
    (hf : ∀ z ∈ A, z.1 ∈ U' ×ˢ V') (h₀ : z₀ ∈ A) (hs : S ⊆ A)
    (ha : scale P C < M * S.card) (hm : ∀ z ∈ S, Mixed T M (a.turn z₀ z)) :
    CollisionLaw S T (M^200) univ (a.turn z₀) (d.atFirst e)
      (sameOn d (a.angles z₀)) d.value := by
  obtain ⟨z,hz,hsmall⟩ := t.split a g hf h₀ hs ha
  let L := defects d (a.angles z₀ z)
  have hbig := t.chosen.scale.huge
  have hp := t.chosen.scale.mpos
  have h₁ : 1 ≤ M := by linarith
  have h₂ : M ≤ M^200 := le_self_pow₀ h₁ (by decide)
  refine ⟨h₁.trans h₂,?_,⟨z,hz⟩,t.chosen.cloud.nonempty,fun _ _ => d.val_pos _,
    fun _ _ _ hj => d.val_mul hj,?_,?_,?_,?_⟩
  · rw [card_univ]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) _).trans
      (t.signs.trans h₂)
  · intro J _
    exact (t.chosen.cloud.ties _).trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  · intro J _ w hw
    exact (t.chosen.cloud.project (hm _ hw) _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ h₁ (by decide)) (Nat.cast_nonneg _))
  · intro J _ D hd he
    obtain ⟨u⟩ := t.inc (J \ L)
    have hn : ∀ i ∈ J \ L, a.angles z₀ z (i,false) ≠ a.angles z₀ z (i,true) := by
      intro i hi hh
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
    have b := u.two (a.rel h₀ (hs hz)) (hm z hz) hn
    have h' := hd.trans hs
    have he' := a.cost t.bed t.chosen g hf h' b (d.val_pos _) (t.top (J \ L))
      (fun _ hx _ hy => a.agree h₀ (h' hx) (h' hy)
        (fun i hi => he _ hx _ hy i (mem_sdiff.mp hi).1))
    calc
      _ ≤ D.card * (d.value (J \ L) * M^60) := mul_le_mul_of_nonneg_left
        ((val_sdiff d J L).trans (mul_le_mul_of_nonneg_left hsmall (d.val_pos _).le))
        (Nat.cast_nonneg _)
      _ = D.card * d.value (J \ L) * M^60 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right he' (by positivity)).trans
        (atom_arith hbig (Nat.cast_nonneg _) ha)
  · intro J _
    exact split_proj (fun _ hw => a.rel h₀ (hs hw)) t.under J

end Trial

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

variable {s r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reserves.bigger_room (a : Bed P U V I F C H K Q Z)
    (h : Reserves K Z B M k m) (hr : r ≤ K) :
    2*(Z^2*r)*Z^6 ≤ H := by
  have hp := h.zpos
  have ht : 2*Z^8 ≤ K := by
    apply le_trans _ ((h.pow (show (9:ℕ) ≤ 1000 by decide)).trans h.top)
    rw [pow_succ' Z 8]
    exact mul_le_mul_of_nonneg_right (by linarith [h.base]) (by positivity)
  calc
    _ = r*(2*Z^8) := by ring
    _ ≤ K*K := mul_le_mul hr ht (by positivity) h.kpos.le
    _ ≤ _ := by rw [← sq]; exact a.room

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reserves.first_cost (h : Reserves K Z B M k m) (hs : 0 ≤ s) (hr : 0 < r) :
    (Z^2*r*Z^8)^4 * (256*M^21*s/(M^25*r^4)) + 192*Z⁻¹*s ≤ 1024*Z⁻¹*s := by
  have hp := h.mpos
  have hz := h.zpos
  have hm : 1 ≤ M := by linarith [h.huge]
  have ht : Z^40 * M^21*Z ≤ M^25 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (h.zle (by decide)) (by positivity))
      h.medium hz.le (by positivity)).trans ((by ring : M*M^21*M = M^23).le.trans
        (pow_le_pow_right₀ hm (by decide)))
  have he : (Z^2*r*Z^8)^4 * (256*M^21*s/(M^25*r^4)) ≤ 256*Z⁻¹*s := by
    rw [← mul_div_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) hz]
    linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hs (pow_nonneg hr.le 4))]
  linarith only [he,mul_nonneg (inv_nonneg.mpr hz.le) hs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.weighted {ι : Type*} [DecidableEq ι] {Y : ℂ → ι}
    (a : Bed P U V I F C H K Q Z) (h : U' ⊆ U) (hl : U.card ≤ 4*U'.card)
    (hr : 0 < r) (he : ((U'.image Y).card : ℝ) ≤ r) :
    ∃ W ⊆ U', U.card ≤ 256 * W.card ∧ ∀ x ∈ W, weighty P Y (Z^2*r) x := by
  let p := weighty P Y (Z^2*r)
  let W := U'.filter p
  let D := U' \ W
  have hz := a.base
  have hp : 0 < Z := by linarith
  have hd : D ⊆ U' := sdiff_subset
  have ht : (D.card:ℝ) * (Z^2*r) ≤ r * P.card := by
    refine le_trans (sum_loads ((hd.trans h).trans a.side₁) (by positivity) ?_)
      (mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card (image_mono Y hd))).trans he) (by positivity))
    intro x hx
    have hh := mem_sdiff.mp hx
    exact le_of_not_ge (fun hh' => hh.2 (mem_filter.mpr ⟨hh.1,hh'⟩))
  have h₁ : (D.card:ℝ) * Z^2 ≤ P.card :=
    le_of_mul_le_mul_right (by nlinarith only [ht]) hr
  have h₂ : (D.card:ℝ) * Z * 2 ≤ U.card := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [a.big₁,h₁]
  have h₃ : 8 * D.card ≤ U.card := by
    have : (8:ℝ) * D.card ≤ U.card := by
      linarith only [h₂,mul_le_mul_of_nonneg_right (by linarith : 4 ≤ Z) (Nat.cast_nonneg D.card)]
    exact_mod_cast this
  have h₄ : D.card + W.card = U'.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  exact ⟨W,filter_subset _ _,by omega,fun _ hx => (mem_filter.mp hx).2⟩

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

namespace Trial

variable (t : Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem support (J : Finset β) :
    d.value J ≤ M^200 * ((T.image (d.atFirst e J)).card:ℝ)^8 := by
  let p := d.atFirst e J
  let r : ℝ := (T.image p).card
  have hr : 0 < r := Nat.cast_pos.mpr (card_pos.mpr (t.chosen.cloud.nonempty.image p))
  have he : ((U'.image (p ∘ X)).card : ℝ) ≤ r := by
    rw [← image_image]
    exact Nat.cast_le.mpr (card_le_card (image_mono p
      ((image_mono X subset_union_left).trans t.chosen.cloud.cover)))
  have a := t.bed
  have c := t.chosen
  have h := c.scale
  have hm := h.mpos
  have hz := h.zpos
  have hp := scale_nn P a.pos
  have hK : r ≤ K := (Nat.cast_le.mpr card_image_le).trans c.cloud.size
  obtain ⟨W,hw,hl,hh⟩ := a.weighted c.sub₁ c.large₁ hr he
  obtain ⟨i,hi,A,ha,hs,ht,hA⟩ := a.fire h.toRoom (hw.trans c.sub₁) c.sub₂ hl
    (by have := c.large₂; omega)
  have hu := fun z hz' => product_subset_product hw (Subset.refl V') (hs z hz')
  obtain ⟨b⟩ := t.read _ hi _ ha hu ht
  by_contra! hg
  apply hA.not_ge
  apply le_trans _ (h.first_cost hp hr)
  apply tag_cost a.toRegular ha ((b.project J).link ha.direct.all) (b.determined J)
    (by linarith [a.base]) (by positivity) (h.bigger_room a hK)
    (fun _ hx => hh _ (mem_product.mp (hs _ hx)).1) (by positivity)
  intro D hd he'
  refine t.tags b ha.direct hu hd he' (by positivity) (le_trans ?_ hg.le)
  rw [mul_pow,← pow_mul,← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [h.huge]) (by decide))
    (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem projected :
    d.value univ ≤ M^9200 * (T.image (d.atFirst e univ)).card := by
  have c := t.chosen
  obtain ⟨i,hi,A,ha,hs,ht,hA⟩ := t.bed.fire c.scale.toRoom c.sub₁ c.sub₂
    (by have := c.large₁; omega) (by have := c.large₂; omega)
  obtain ⟨b⟩ := t.read _ hi _ ha hs ht
  obtain ⟨z₀,h₀,D,hd,he,hm⟩ := c.mixing t.bed.toRegular ha.direct hA
    (fun _ hx => mem_union_left _ (mem_product.mp (hs _ hx)).1)
    (b.travel.mono Subset.rfl (union_subset_union c.sub₁ c.sub₂) Subset.rfl)
  have h := (t.law b ha.direct hs h₀ hd he hm).bound (fun J _ => t.support J)
  rw [← pow_mul] at h
  exact h

end Trial

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

variable {j : β × Bool → ℕ} {z₀ : Comparison} {D : Finset Comparison}
    {f : Comparison → d.Scalars}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Cloud.on_projection {W : Finset ℂ} (c : Cloud P U X T K M) (p : d.Space →+ d.Space)
    (hw : W ⊆ U) (h : W.Nonempty) :
    (W.card:ℝ) * (T.image p).card ≤ M^2 * P.card * (W.image (p ∘ X)).card := by
  have hm : 0 < M := by linarith [c.large]
  have ht := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr c.nonempty)
  obtain ⟨D,hd,hb,he⟩ := Additive.pool (p ∘ X) (h.image (p ∘ X))
    (D := W) (fun _ hx => mem_image_of_mem _ hx)
  have h₀ : D.image X ⊆ T := (image_mono X (hd.trans hw)).trans c.cover
  have h₁ : ∀ x ∈ D.image X, ∀ y ∈ D.image X, p x = p y := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    exact he a ha b hb'
  have h₂ : ((T.image p).card : ℝ) * (D.image X).card ≤ M*T.card := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr ((Additive.diff_fiber p h₁).trans
      (card_le_card (sub_subset_sub Subset.rfl h₀)))).trans c.diff
  have h₃ : (D.card:ℝ) * (T.image p).card ≤ M^2 * P.card := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hm.le (Nat.cast_nonneg P.card)),
      mul_le_mul_of_nonneg_right (c.condense (hd.trans hw) Subset.rfl)
        (Nat.cast_nonneg (T.image p).card)]
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr hb
  rw [Nat.cast_mul] at h₄
  linarith only [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (W.image (p ∘ X)).card),
    mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (T.image p).card)]

namespace Trial

variable (t : Trial d P U V U' V' I F C H K Q Z B M k m X e j T E R)
include t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem on_left (p : d.Space →+ d.Space) :
    ((T.image p).card : ℝ) ≤ M^4 * (U.image (p ∘ X)).card := by
  have hn := t.bed.npos
  have hz := t.chosen.scale.zpos
  have hm := t.chosen.scale.mpos
  have hu : (P.card:ℝ) ≤ 2*Z*U'.card := by
    have hl : (U.card:ℝ) ≤ 4 * U'.card := by exact_mod_cast t.chosen.large₁
    linarith only [mul_le_mul_of_nonneg_left hl hz.le,t.bed.big₁]
  have hp : 0 < (U'.card:ℝ) := pos_of_mul_pos_right (hn.trans_le hu) (by positivity)
  have hr : 2 * Z * M^2 ≤ M^4 := calc
    _ ≤ M * M * M^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith [t.chosen.scale.huge]) t.chosen.scale.medium hz.le hm.le)
      (by positivity)
    _ = M^4 := by ring
  have hh := t.chosen.cloud.on_projection p subset_union_left
    (card_pos.mp (Nat.cast_pos.mp hp))
  apply le_of_mul_le_mul_left _ hp
  apply le_trans hh
  calc
    _ ≤ M^2*(2*Z*U'.card)*(U.image (p ∘ X)).card := by
      gcongr
      exact t.chosen.sub₁
    _ = U'.card * (2*Z*M^2) * (U.image (p ∘ X)).card := by ring
    _ ≤ _ := by rw [mul_assoc (U'.card:ℝ)]; gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem value_left :
    d.value univ ≤ M^9204 * (U.image ((d.atFirst e univ) ∘ X)).card := by
  have hm := t.chosen.scale.mpos
  exact t.projected.trans ((mul_le_mul_of_nonneg_left (t.on_left _) (by positivity :
    0 ≤ M^9200)).trans (by rw [← mul_assoc,← pow_add]))

end Trial

end Erdos89.Local

end
end


/- JointTest -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Digits.Tower (d : Digits β) := (i : β × Bool) → ℕ → ℂ → d.G i.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def jointDepth (d : Digits β) (X : d.Tower) (e : β × Bool → ℕ) (x : ℂ) : d.Space :=
  fun i => X i (e i) x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def initials (d : Digits β) (X : d.Tower) (x : ℂ) : (i : β) → d.G i :=
  fun i => X (i,false) 1 x

structure JointData (d : Digits β) (P U V : Finset ℂ) (I : Finset α) (F : α → Finset Segment)
    (H B : ℝ) (X : d.Tower) : Prop where
  scalar : ∀ i, ScalarData P U V I F H B (X i) (d.step i.1)
  read : ∀ e, (∀ i, 1 ≤ e i) → ∀ i ∈ I, ∀ A, Both P H A → (∀ z ∈ A, z.1 ∈ U ×ˢ V) →
    (∀ z ∈ A, z.2 ∈ F i) → Nonempty (Reading d P (U ∪ V) (jointDepth d X e) e A)

structure JointRoom (d : Digits β) (K Q Z B M : ℝ) (k m : ℕ) : Prop
    extends Reserves K Z B M k m where
  size : 2 * Fintype.card β ≤ m
  signs : (4:ℝ) ^ Fintype.card β ≤ M
  primes : d.moduli univ ≤ 2 ^ m
  sample : 8 * (Fintype.card (β × Bool) : ℝ) ≤ Q
  pack : B * (B^257)^Fintype.card (β × Bool) ≤ K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem choose_dirs (ht : ∀ x ∈ E, ∀ i, drop (d.step i.1) (e i) (x i) = 0)
    (hv : ∀ i, ∃ x ∈ E-E, x i ≠ 0) : ∃ j, Directions d j E := by
  let Q (i : β × Bool) (r : ℕ) := ∃ x ∈ E-E, drop (d.step i.1) r (x i) ≠ 0
  let j (i) := Nat.findGreatest (Q i) (e i)
  refine ⟨j,?_,?_⟩
  · intro x hx i
    by_cases h : j i + 1 ≤ e i
    · exact of_not_not fun h' => Nat.findGreatest_is_greatest (P := Q i)
        (Nat.lt_succ_self (j i)) h ⟨x,hx,h'⟩
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    refine drop_vanish (n := e i) ?_ (by omega)
    change drop _ _ (a i - b i) = 0
    rw [map_sub,ht a ha i,ht b hb i,sub_self]
  · intro i
    have h : Q i 0 := hv i
    exact Nat.findGreatest_spec (Nat.zero_le (e i)) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem depth_first {ι : Type*} [AddCommGroup ι] {Y : ℕ → ℂ → ι} {p : ι →+ ι}
    (h : ∀ i, p ∘ Y (i+1) = Y i) (x : ℂ) (he : 1 ≤ n) :
    drop p (n-1) (Y n x) = Y 1 x := by
  induction n,he using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hh : drop p 1 (Y (n+1) x) = Y n x := congrFun (h n) x
    rw [show n+1-1 = n-1+1 by omega,drop_add,hh,ih]

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Local

open Motion

variable {β : Type} [DecidableEq β] [Fintype β]

variable {d : Digits β} {P U V U' V' : Finset ℂ} {Z C H K Q B R M N : ℝ}
    {α : Type*} [DecidableEq α] {I : Finset α} {F : α → Finset Segment}
    {m n k : ℕ} {A S : Finset Comparison} {z : Comparison} {J L : Finset β}
    {X Y : ℂ → d.Space} {T E : Finset d.Space} {φ ψ : d.Space ≃+ d.Space}
    {v w : d.Scalars} {e : β × Bool → ℕ} {a b x y : d.Space}

namespace JointData

variable {X : d.Tower} (s : JointData d P U V I F H B X)
include s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem proj (he : ∀ i, 1 ≤ e i) :
    (U.image ((d.atFirst e univ) ∘ jointDepth d X e)).card ≤ (U.image (initials d X)).card := by
  let f : ((i : β) → d.G i) → d.Space := fun x i => if i.2 then 0 else x i.1
  have hh : (d.atFirst e univ) ∘ jointDepth d X e = f ∘ initials d X := by
    funext x i
    rcases i with ⟨i,b⟩
    cases b
    · simpa [Digits.atFirst,Digits.cut,jointDepth,initials,f] using
        depth_first (s.scalar (i,false)).step x (he (i,false))
    · simp [Digits.atFirst,Digits.cut,f]
  rw [hh,← image_image]
  exact card_image_le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem trial (a : Bed P U V I F C H K Q Z) (h : JointRoom d K Q Z B M k m) :
    ∃ e, (∀ i, 1 ≤ e i) ∧ ∃ U' V' j T E R,
      Trial d P U V U' V' I F C H K Q Z B M k m (jointDepth d X e) e j T E R := by
  obtain ⟨e,he,hd⟩ := simultaneous_depths (G := fun i : β × Bool => d.G i.1)
    a h.toRoom X (fun i => d.step i.1) (fun i => (s.scalar i).ladder)
  let Y := jointDepth d X e
  have hb : compatible P H (U ×ˢ V) Y I F := by
    intro i hi A ha hu hv
    obtain ⟨b⟩ := s.read e he _ hi _ ha hu hv
    exact ⟨_,⟨b.act⟩⟩
  have hp := h.bpos
  have h₀ := joint_support (G := fun i : β × Bool => d.G i.1) (X := Y)
    a h.toRoom h.sample hd
  obtain ⟨U',V',T,E,R,c⟩ := a.choose_labels h.toReserves hb h₀ (by positivity) h.pack
  have ht : ∀ x ∈ T, ∀ i, drop (d.step i.1) (e i) (x i) = 0 := by
    intro x hx i
    rw [c.whole] at hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact depth_vanish (s.scalar i).step u
      ((s.scalar i).base _ (union_subset_union c.sub₁ c.sub₂ hu)) _
  have hv : ∀ i, ∃ x ∈ E-E, x i ≠ 0 := fun i =>
    c.visible a (Pi.evalAddMonoidHom (fun i : β × Bool => d.G i.1) i) (hd i)
  obtain ⟨j,hj⟩ := choose_dirs (fun _ hx => ht _ (c.subset hx)) hv
  refine ⟨e,he,U',V',j,T,E,R,a,c,h.size,h.signs,h.primes,hj,?_,?_⟩
  · intro x hx i
    rw [← drop_succ,Nat.sub_add_cancel (he (i,false))]
    exact ht _ hx (i,false)
  · intro i hi A ha hu hw
    exact s.read e he _ hi _ ha (fun _ hx => product_subset_product c.sub₁ c.sub₂
      (hu _ hx)) hw

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem test (a : Bed P U V I F C H K Q Z) (h : JointRoom d K Q Z B M k m) :
    (d.moduli univ : ℝ) ≤ M^9204 * (U.image (initials d X)).card := by
  obtain ⟨e,he,U',V',j,T,E,R,t⟩ := s.trial a h
  have hm := h.mpos
  exact t.value_left.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.proj he))
    (by positivity))

end JointData

end Erdos89.Local

end
end
