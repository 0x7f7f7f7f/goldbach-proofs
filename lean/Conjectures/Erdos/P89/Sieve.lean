import Mathlib
import Conjectures.Erdos.P89.Lattice

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- SievePoly -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

variable {ι X : Type*}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def term (z : ι → X → ℝ) (s : Finset ι) (x : X) : ℝ := ∏ i ∈ s, z i x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem term_empty (z : ι → X → ℝ) (x : X) : term z ∅ x = 1 := prod_empty

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem term_union [DecidableEq ι] (z : ι → X → ℝ) {B D : Finset ι} (h : Disjoint B D) (x : X) :
    term z (B ∪ D) x = term z B x * term z D x := prod_union h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Poly (z : ι → X → ℝ) (w : ι → ℝ) (B : Finset ι) (L M c : ℝ) (f : X → ℝ) : Prop :=
  ∃ a : Finset ι → ℝ, a ∅ = c ∧
    (∀ s ⊆ B, |a s| ≤ M) ∧ (∀ s ⊆ B, a s ≠ 0 → (∑ i ∈ s, w i) ≤ L) ∧
    ∀ x, f x = ∑ s ∈ B.powerset, a s * term z s x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_union_pow [DecidableEq ι] {B D : Finset ι} (h : Disjoint B D) (f : Finset ι → ℝ) :
    ∑ s ∈ (B ∪ D).powerset, f s =
      ∑ b ∈ B.powerset, ∑ d ∈ D.powerset, f (b ∪ d) := by
  let g : Finset ι × Finset ι → ℝ := fun u => f (u.1 ∪ u.2)
  rw [← sum_product _ _ g]
  symm
  apply sum_nbij' (fun p => p.1 ∪ p.2) (fun s => (s ∩ B,s ∩ D))
  · intro p hp
    have m := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp m.1) (mem_powerset.mp m.2))
  · intro s _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨b,d⟩ hp
    have m := mem_product.mp hp
    have hb : b ⊆ B := mem_powerset.mp m.1
    have hd : d ⊆ D := mem_powerset.mp m.2
    apply Prod.ext <;> dsimp only
    · rw [union_inter_distrib_right, inter_eq_left.mpr hb,
        disjoint_iff_inter_eq_empty.mp (h.symm.mono_left hd), union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.mpr hd,
        disjoint_iff_inter_eq_empty.mp (h.mono_left hb), empty_union]
  · intro s hs
    exact (inter_union_distrib_left s B D).symm.trans (inter_eq_left.mpr (mem_powerset.mp hs))
  · intro p _
    rfl

namespace Poly

variable {z : ι → X → ℝ} {w : ι → ℝ} {B D : Finset ι}
    {L M c L' M' c' : ℝ} {f g : X → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coeff_nonneg (h : Poly z w B L M c f) : 0 ≤ M := by
  obtain ⟨a,_,hm,_⟩ := h
  exact (abs_nonneg _).trans (hm ∅ (empty_subset B))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mono (h : Poly z w B L M c f) (hl : L ≤ L') (hm : M ≤ M') :
    Poly z w B L' M' c f := by
  obtain ⟨a,ha,hb,hc,he⟩ := h
  exact ⟨a,ha,fun s hs => (hb s hs).trans hm,fun s hs hne => (hc s hs hne).trans hl,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem add (hf : Poly z w B L M c f) (hg : Poly z w B L M' c' g) :
    Poly z w B L (M+M') (c+c') (fun x => f x + g x) := by
  obtain ⟨a,ha,hb,hc,he⟩ := hf
  obtain ⟨b,ha',hb',hc',he'⟩ := hg
  refine ⟨fun s => a s + b s,congrArg₂ (· + ·) ha ha',fun s hs =>
    (abs_add_le _ _).trans (add_le_add (hb s hs) (hb' s hs)),?_,?_⟩
  · intro s hs hne
    by_cases h : a s = 0
    · exact hc' s hs (by simpa [h] using hne)
    · exact hc s hs h
  · intro x
    simp only [he x, he' x, add_mul, sum_add_distrib]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem const_mul (r : ℝ) (hf : Poly z w B L M c f) :
    Poly z w B L (|r| * M) (r*c) (fun x => r * f x) := by
  obtain ⟨a,ha,hb,hc,he⟩ := hf
  refine ⟨fun s => r * a s,congrArg (r * ·) ha,?_,?_,?_⟩
  · intro s hs
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb s hs) (abs_nonneg _)
  · exact fun s hs h => hc s hs (right_ne_zero_of_mul h)
  · intro x
    simp only [he x,mul_sum,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mul [DecidableEq ι] (hf : Poly z w B L M c f) (hg : Poly z w D L' M' c' g) (h : Disjoint B D) :
    Poly z w (B ∪ D) (L+L') (M*M') (c*c') (fun x => f x * g x) := by
  have hf_nonneg := hf.coeff_nonneg
  obtain ⟨a,ha,hb,hc,he⟩ := hf
  obtain ⟨b,ha',hb',hc',he'⟩ := hg
  refine ⟨fun s => a (s ∩ B) * b (s ∩ D),by simp [ha,ha'],?_,?_,?_⟩
  · intro s _
    rw [abs_mul]
    exact mul_le_mul (hb _ inter_subset_right) (hb' _ inter_subset_right)
      (abs_nonneg _) hf_nonneg
  · intro s hs hne
    have h1 := hc (s ∩ B) inter_subset_right (left_ne_zero_of_mul hne)
    have h2 := hc' (s ∩ D) inter_subset_right (right_ne_zero_of_mul hne)
    have hd := h.mono (show s ∩ B ⊆ B from inter_subset_right)
      (show s ∩ D ⊆ D from inter_subset_right)
    have heq := (inter_union_distrib_left s B D).symm.trans (inter_eq_left.mpr hs)
    exact (show (∑ i ∈ s, w i) = _ from (congrArg (fun t => ∑ i ∈ t, w i) heq.symm).trans
      (sum_union hd)).trans_le (add_le_add h1 h2)
  · intro x
    dsimp only
    rw [he,he',sum_mul_sum, sum_union_pow h]
    refine sum_congr rfl fun s hs => sum_congr rfl fun t ht => ?_
    have hs' := mem_powerset.mp hs
    have ht' := mem_powerset.mp ht
    rw [union_inter_distrib_right,union_inter_distrib_right,
      inter_eq_left.mpr hs',inter_eq_left.mpr ht',
      disjoint_iff_inter_eq_empty.mp (h.symm.mono_left ht'),
      disjoint_iff_inter_eq_empty.mp (h.mono_left hs'),union_empty,empty_union,
      term_union _ (h.mono hs' ht')]
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem empty (z : ι → X → ℝ) (w : ι → ℝ) (c : ℝ) :
    Poly z w ∅ 0 |c| c (fun _ => c) := by
  exact ⟨fun _ => c,rfl,fun _ _ => le_rfl,fun _ h _ => by simp [subset_empty.mp h],
    fun _ => by simp⟩

end Poly
end Erdos89.Sieve
end
end


/- ResidueKernels -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

section
variable {Y : Type*} [Fintype Y]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def center (x y : Y) : ℝ :=
  (if y = x then (Fintype.card Y : ℝ) else 0) - 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem center_eq (x : Y) : center x x = (Fintype.card Y : ℝ) - 1 := by
  simp [center]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem center_ne {x y : Y} (hne : y ≠ x) : center x y = -1 := by simp [center,hne]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem center_symm (x y : Y) : center x y = center y x := by
  simp only [center,eq_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem center_abs (x y : Y) : |center x y| ≤ (Fintype.card Y : ℝ) := by
  have hc : (1:ℝ) ≤ Fintype.card Y := by
    have : Nonempty Y := ⟨x⟩
    exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card Y)
  by_cases h : y = x
  · rw [h,center_eq,abs_le]
    constructor <;> linarith
  · rw [center_ne h, abs_neg, abs_one]
    exact hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem center_sum (x : Y) : ∑ z, center x z = 0 := by
  simp [center,sum_sub_distrib]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem center_convolution (x y : Y) :
    ∑ z, center x z * center y z = (Fintype.card Y : ℝ) * center x y := by
  calc
    _ = ∑ z : Y, ((if z = x then (Fintype.card Y : ℝ) * center y z else 0) -
        center y z) := by
      refine sum_congr rfl fun z _ => ?_
      unfold center
      rw [sub_mul,one_mul,ite_mul,zero_mul]
    _ = _ := by rw [sum_sub_distrib,center_sum,sub_zero,sum_ite_eq',if_pos (mem_univ _),
      center_symm y x]

end

variable {ι R : Type*} {Y : ι → Type*} [∀ i, Fintype (Y i)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def kernel (res : ∀ i, R → Y i) (i : ι) (a : R × R) := center (res i a.1) (res i a.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Tuple (Y : ι → Type*) (S : Finset ι) := (i : S) → Y i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem term_bound (res : ∀ i, R → Y i) (S : Finset ι) (x y : R) :
    |term (kernel res) S (x,y)| ≤ ∏ i ∈ S, (Fintype.card (Y i) : ℝ) := by
  rw [term,Finset.abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => center_abs _ _

section
variable [DecidableEq ι] (res : ∀ i, R → Y i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def part (S : Finset ι) (x : R) (i : ι) (r : Y i) :=
  if i ∈ S then center (res i x) r else (1:ℝ)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem part_product {S U : Finset ι} (hs : S ⊆ U) (x y : R) :
    (∏ i : U, part res S x i (res i y)) = term (kernel res) S (x,y) := by
  rw [← prod_subtype U (fun _ => Iff.rfl) (fun i => part res S x i (res i y))]
  unfold part
  rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem part_complete (S T : Finset ι) (x y : R) :
    (∏ i : ↥(S ∪ T), ∑ r : Y i, part res S x i r * part res T y i r) =
      (Fintype.card (Tuple Y (S ∪ T)) : ℝ) *
        (if S = T then term (kernel res) S (x,y) else 0) := by
  split
  next he =>
    subst T
    rw [union_idempotent]
    unfold Tuple
    rw [Fintype.card_pi, Nat.cast_prod,term,
      prod_subtype S (fun _ => Iff.rfl), ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [part,i.property,if_true,kernel]
    exact center_convolution _ _
  next he =>
    rw [mul_zero]
    have hex : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
      by_contra! h
      apply he
      ext i
      exact ⟨(h i).1,(h i).2⟩
    obtain ⟨i,hi⟩ := hex
    rcases hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · apply prod_eq_zero (mem_univ (⟨i,mem_union.mpr (Or.inl h₁)⟩ : ↥(S ∪ T)))
      simp [part,h₁,h₂]
    · apply prod_eq_zero (mem_univ (⟨i,mem_union.mpr (Or.inr h₁)⟩ : ↥(S ∪ T)))
      simp [part,h₁,h₂]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem complete_gram (S T : Finset ι) (x y : R)
    (rep : Tuple Y (S ∪ T) → R) (hrep : ∀ a, ∀ i : ↥(S ∪ T), res i (rep a) = a i) :
    (∑ a, term (kernel res) S (x,rep a) * term (kernel res) T (y,rep a)) =
      (Fintype.card (Tuple Y (S ∪ T)) : ℝ) *
        (if S = T then term (kernel res) S (x,y) else 0) := by
  rw [← part_complete res S T x y,Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← part_product res (subset_union_left : S ⊆ S ∪ T),
      ← part_product res (subset_union_right : T ⊆ S ∪ T),← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [hrep a i]

end
end Erdos89.Sieve
end
end


/- Gram -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

section

variable {R J : Type*} {U V : Finset R} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sdiff_sum_bound {f : R → ℝ} (hf : ∀ z, |f z| ≤ M) (h : U ⊆ V) :
    |(∑ z ∈ V, f z) - ∑ z ∈ U, f z| ≤ ((V.card : ℝ) - U.card) * M := by
  rw [← sum_sdiff_eq_sub h]
  apply (abs_sum_le_sum_abs ..).trans
  have hcard : ((V \ U).card : ℝ) = V.card - (U.card : ℝ) := by
    rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
  apply (sum_le_card_nsmul _ _ M (fun z _ => hf z)).trans
  rw [nsmul_eq_mul,hcard]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_shift_bound [AddGroup R] {f : R → ℝ} (hf : ∀ z, |f z| ≤ M) (h : U ⊆ V)
    {a : R} (ha : ∀ z ∈ U, z + a ∈ V) :
    |(∑ z ∈ U, f z) - ∑ z ∈ U, f (z + a)| ≤ 2 * ((V.card : ℝ) - U.card) * M := by
  have hi : Function.Injective (· + a) := fun _ _ e => add_right_cancel e
  have h' : U.image (· + a) ⊆ V := image_subset_iff.mpr ha
  have h₁ := sdiff_sum_bound hf h
  have h₂ := sdiff_sum_bound hf h'
  rw [card_image_of_injective _ hi, sum_image hi.injOn] at h₂
  rw [abs_sub_comm] at h₁
  apply (abs_sub_le _ (∑ z ∈ V, f z) _).trans
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_average_bound [AddGroup R] [Fintype J] [Nonempty J]
    {f : R → ℝ} (hf : ∀ z, |f z| ≤ M) (h : U ⊆ V)
    (a : J → R) (ha : ∀ j, ∀ z ∈ U, z + a j ∈ V) {b : ℝ}
    (hb : ∀ z : R, ∑ j, f (z + a j) = Fintype.card J * b) :
    |(∑ z ∈ U, f z) - U.card * b| ≤ 2 * ((V.card : ℝ) - U.card) * M := by
  have hp : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  have heq (t : ℝ) : (Fintype.card J : ℝ) * |t| = |(Fintype.card J : ℝ) * t| := by
    rw [abs_mul,abs_of_pos hp]
  rw [heq]
  have he : (Fintype.card J : ℝ) * ((∑ z ∈ U, f z) - U.card * b) =
      ∑ j : J, ((∑ z ∈ U, f z) - ∑ z ∈ U, f (z + a j)) := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm]
    simp_rw [hb]
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (sum_le_card_nsmul _ _ _ (fun j _ => sum_shift_bound hf h (ha j)))
  rw [card_univ,nsmul_eq_mul]

end

section

variable {ι R : Type*} [DecidableEq ι] [AddCommGroup R] {Y : ι → Type*}
  [∀ i, AddCommGroup (Y i)] [∀ i, Fintype (Y i)]
  (res : ∀ i, R → Y i) (hadd : ∀ i, ∀ x y, res i (x+y) = res i x + res i y)
  {S T : Finset ι} (a : Tuple Y (S ∪ T) → R)
  (ha : ∀ j, ∀ i : ↥(S ∪ T), res i (a j) = j i)

include hadd ha in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shifted_complete_gram (x y z : R) :
    (∑ j, term (kernel res) S (x,z+a j) * term (kernel res) T (y,z+a j)) =
      (Fintype.card (Tuple Y (S ∪ T)) : ℝ) *
        (if S = T then term (kernel res) S (x,y) else 0) := by
  let v : Tuple Y (S ∪ T) := fun i => res i z
  let b := fun j : Tuple Y (S ∪ T) => z + a (j - v)
  have hb : ∀ j, ∀ i : ↥(S ∪ T), res i (b j) = j i := by
    intro j i
    unfold b
    rw [hadd,ha,Pi.sub_apply]
    change res i z + (j i - res i z) = _
    abel
  rw [← complete_gram res S T x y b hb]
  exact ((Equiv.subRight v).sum_comp (fun j =>
    term (kernel res) S (x,z+a j) * term (kernel res) T (y,z+a j))).symm

include hadd ha in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gram_bound {U V : Finset R} (h : U ⊆ V)
    (hv : ∀ j, ∀ z ∈ U, z + a j ∈ V)
    {Q : ℝ} (hs : (∏ i ∈ S, (Fintype.card (Y i) : ℝ)) ≤ Q)
    (ht : (∏ i ∈ T, (Fintype.card (Y i) : ℝ)) ≤ Q) (x y : R) :
    |(∑ z ∈ U, term (kernel res) S (x,z) * term (kernel res) T (y,z)) -
      U.card * (if S = T then term (kernel res) S (x,y) else 0)| ≤
        2 * ((V.card : ℝ) - U.card) * Q ^ 2 := by
  apply sum_average_bound _ h a hv (shifted_complete_gram res hadd a ha x y)
  intro z
  rw [abs_mul,sq]
  have h₁ := (term_bound res S x z).trans hs
  have h₂ := (term_bound res T y z).trans ht
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

end
end Erdos89.Sieve
end
end


/- SmallReps -/
section
noncomputable section
open Finset NumberField IsDedekindDomain
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def width (K : Type) [Field K] [NumberField K] : ℝ :=
  ∑ σ : K →+* ℂ, ∑ i, ‖emb σ (RingOfIntegers.basis K i)‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem width_nonneg (K : Type) [Field K] [NumberField K] : 0 ≤ width K :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reduce_basis (x : 𝓞 K) {N : ℕ} (hN : 0 < N) :
    ∃ y ∈ box K (width K * N), ∃ z : 𝓞 K, x = y + N * z := by
  let b := RingOfIntegers.basis K
  let c := fun i => (b.repr x) i
  let a := fun i => c i % (N:ℤ)
  let d := fun i => c i / (N:ℤ)
  have h (i) : a i + (N:ℤ) * d i = c i := Int.emod_add_mul_ediv .. 
  have hp : (0:ℤ) < N := by exact_mod_cast hN
  refine ⟨∑ i, (a i : 𝓞 K) * b i,?_,∑ i, (d i : 𝓞 K) * b i,?_⟩
  · apply mem_box.mpr
    intro σ
    rw [map_sum]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ i, ‖emb σ (b i)‖ * N := by
        refine sum_le_sum fun i _ => ?_
        rw [map_mul,map_intCast,norm_mul,Complex.norm_intCast,mul_comm]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have ha : 0 ≤ a i := Int.emod_nonneg (c i) hp.ne'
        rw [abs_of_nonneg (by exact_mod_cast ha : (0:ℝ) ≤ a i)]
        exact_mod_cast (Int.emod_lt_of_pos (c i) hp).le
      _ ≤ _ := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact single_le_sum (f := fun τ => ∑ i, ‖emb τ (b i)‖)
          (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ σ)
  · rw [mul_sum,← sum_add_distrib]
    apply (b.sum_repr x).symm.trans
    apply sum_congr rfl
    intro i _
    change c i • b i = _
    rw [zsmul_eq_mul,← h i,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Place (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def modulus (e : Place K → ℕ) (p : Place K) := p.asIdeal ^ e p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem modulus_ne_zero (e : Place K → ℕ) (p : Place K) : modulus e p ≠ 0 :=
  pow_ne_zero _ p.prime.ne_zero

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def normQ (e : Place K → ℕ) (p : Place K) : ℝ := Ideal.absNorm (modulus e p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem normQ_pos (e : Place K → ℕ) (p : Place K) : 0 < normQ e p := by
  apply Nat.cast_pos.mpr
  exact Nat.pos_of_ne_zero fun h => modulus_ne_zero e p (Ideal.absNorm_eq_zero_iff.mp h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem one_le_normQ (e : Place K → ℕ) (p : Place K) : 1 ≤ normQ e p := by
  have hh := Nat.cast_pos.mp (normQ_pos e p)
  unfold normQ
  exact_mod_cast (show 1 ≤ Ideal.absNorm (modulus e p) from hh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Res (e : Place K → ℕ) (p : Place K) := 𝓞 K ⧸ modulus e p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
instance (e : Place K → ℕ) (p : Place K) : CommRing (Res e p) :=
  inferInstanceAs (CommRing (𝓞 K ⧸ modulus e p))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
instance (e : Place K → ℕ) (p : Place K) : Fintype (Res e p) :=
  @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ (modulus_ne_zero e p))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_res (e : Place K → ℕ) (p : Place K) :
    (Fintype.card (Res e p) : ℝ) = normQ e p := by
  rw [← Nat.card_eq_fintype_card,normQ,Ideal.absNorm_eq_natCard]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def residue (e : Place K → ℕ) (p : Place K) (x : 𝓞 K) : Res e p :=
  Ideal.Quotient.mk (modulus e p) x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem residue_add (e : Place K → ℕ) (p : Place K) (x y : 𝓞 K) :
    residue e p (x+y) = residue e p x + residue e p y :=
  map_add (Ideal.Quotient.mk _) _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem residue_eq (e : Place K → ℕ) (p : Place K) (x y : 𝓞 K) :
    residue e p x = residue e p y ↔ x-y ∈ modulus e p := Ideal.Quotient.eq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prod_normQ (e : Place K → ℕ) (S : Finset (Place K)) :
    ∏ i ∈ S, normQ e i = (Ideal.absNorm (∏ i ∈ S, modulus e i) : ℝ) := by
  rw [map_prod,Nat.cast_prod]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exists_short_rep (e : Place K → ℕ) (S : Finset (Place K))
    (a : Sieve.Tuple (Res e) S) :
    ∃ y ∈ box K (width K * ∏ i ∈ S, normQ e i), ∀ i : S, residue e i y = a i := by
  have hcop : Pairwise (Function.onFun IsCoprime (fun i : S => modulus e i)) :=
    fun i j hij => HeightOneSpectrum.isCoprime_pow_of_ne _ _ (fun h => hij (Subtype.ext h)) _ _
  obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective hcop a
  let I := ∏ i ∈ S, modulus e i
  have hN : 0 < Ideal.absNorm I := by
    exact Nat.pos_of_ne_zero fun h => (prod_ne_zero_iff.mpr fun i _ => modulus_ne_zero e i)
      (show I = 0 from Ideal.absNorm_eq_zero_iff.mp h)
  obtain ⟨y,hy,z,hz⟩ := reduce_basis x hN
  rw [prod_normQ]
  refine ⟨y,hy,fun i => ?_⟩
  apply Eq.trans _ (hx i)
  apply (residue_eq e i _ _).mpr
  have hi : I ≤ modulus e i := Ideal.dvd_iff_le.mp (dvd_prod_of_mem _ i.property)
  apply hi
  rw [hz, show y - (y + (Ideal.absNorm I : 𝓞 K) * z) =
    -((Ideal.absNorm I : 𝓞 K) * z) by ring]
  exact I.neg_mem (I.mul_mem_right _ (Ideal.absNorm_mem I))

end Erdos89.Lattice
end
end


/- Truncation -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

variable {ι X : Type*}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def truncSum (s : Finset ι) (k : ℕ) (a : ι → ℝ) :=
  ∑ u ∈ s.powerset, if u.card < k then ∏ i ∈ u, a i else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def layer (s : Finset ι) (k : ℕ) (a : ι → ℝ) :=
  ∑ u ∈ s.powersetCard k, ∏ i ∈ u, a i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem truncSum_insert [DecidableEq ι] {i : ι} {s : Finset ι}
    (hi : i ∉ s) (k : ℕ) (a : ι → ℝ) :
    truncSum (insert i s) (k+1) a =
      truncSum s (k+1) a + a i * truncSum s k a := by
  unfold truncSum
  rw [sum_powerset_insert hi,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun u hu => ?_)
  have h : i ∉ u := fun he => hi (mem_powerset.mp hu he)
  simp only [card_insert_of_notMem h,Nat.add_lt_add_iff_right,prod_insert h,mul_ite,mul_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem layer_insert [DecidableEq ι] {i : ι} {s : Finset ι}
    (hi : i ∉ s) (k : ℕ) (a : ι → ℝ) :
    layer (insert i s) (k+1) a =
      layer s (k+1) a + a i * layer s k a := by
  simp only [layer,powersetCard_eq_filter,sum_filter]
  rw [sum_powerset_insert hi,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun u hu => ?_)
  have h : i ∉ u := fun he => hi (mem_powerset.mp hu he)
  simp only [card_insert_of_notMem h,Nat.add_right_cancel_iff,prod_insert h,mul_ite,mul_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem layer_nonneg {s : Finset ι} {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (k : ℕ) :
    0 ≤ layer s k a :=
  sum_nonneg fun _ hu => prod_nonneg fun i hi => ha i ((mem_powersetCard.mp hu).1 hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem layer_mul_const (s : Finset ι) (k : ℕ) (a : ι → ℝ) (c : ℝ) :
    layer s k (fun i => c * a i) = c^k * layer s k a := by
  unfold layer
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hu).2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem truncSum_error {s : Finset ι} {a b t : ι → ℝ}
    (ha : ∀ i ∈ s, |a i| ≤ b i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (h : ∀ i ∈ s, |1+a i| ≤ 1+t i) (k : ℕ) :
    |(∏ i ∈ s, (1+a i)) - truncSum s k a| ≤
      (∏ i ∈ s, (1+t i)) * layer s k b := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k
    · simp [truncSum,layer]
    · simp [truncSum,layer, powersetCard_eq_filter,sum_filter]
  | @insert i s hi ih =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp only [truncSum,layer,not_lt_zero,if_false,sum_const_zero,
        powersetCard_zero,sum_singleton,prod_empty,sub_zero,mul_one,Finset.abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have ha' : ∀ j ∈ s, |a j| ≤ b j := fun j hj => ha j (mem_insert_of_mem hj)
    have ht' : ∀ j ∈ s, 0 ≤ t j := fun j hj => ht j (mem_insert_of_mem hj)
    have h' : ∀ j ∈ s, |1 + a j| ≤ 1 + t j := fun j hj => h j (mem_insert_of_mem hj)
    have hbi := ha i (mem_insert_self ..)
    have hti := ht i (mem_insert_self ..)
    have hpos : 0 ≤ ∏ j ∈ s, (1+t j) :=
      prod_nonneg fun j hj => add_nonneg zero_le_one (ht' j hj)
    have hbl : 0 ≤ layer s (k+1) b :=
      layer_nonneg (fun j hj => (abs_nonneg _).trans (ha' j hj)) _
    have hbk : 0 ≤ layer s k b :=
      layer_nonneg (fun j hj => (abs_nonneg _).trans (ha' j hj)) _
    rw [truncSum_insert hi,layer_insert hi,prod_insert hi,prod_insert hi,
      show (1 + a i) * (∏ j ∈ s, (1+a j)) -
          (truncSum s (k+1) a + a i * truncSum s k a) =
        ((∏ j ∈ s, (1+a j)) - truncSum s (k+1) a) +
          a i * ((∏ j ∈ s, (1+a j)) - truncSum s k a) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    apply le_trans (add_le_add (ih ha' ht' h' (k+1))
      (mul_le_mul hbi (ih ha' ht' h' k) (abs_nonneg _) ((abs_nonneg _).trans hbi)))
    have hbi' := (abs_nonneg _).trans hbi
    rw [← mul_assoc (b i),mul_comm (b i) (∏ j ∈ s, (1+t j)),mul_assoc,← mul_add,
        mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hti)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pass (B : Finset ι) (z : ι → X → ℝ) (x : X) : ℝ :=
  ∏ i ∈ B, (1 + (-1/2 : ℝ) * z i x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def partialPass (B : Finset ι) (k : ℕ) (z : ι → X → ℝ) (x : X) :=
  truncSum B k (fun i => (-1/2 : ℝ) * z i x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def excess (B : Finset ι) (k : ℕ) (t : ι → ℝ) (C : ℝ) (z : ι → X → ℝ) (x : X) :=
  (Real.exp C * (1/2)^k) * layer B k (fun i => z i x + 4*t i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem block_error {B : Finset ι} {t : ι → ℝ} {C : ℝ} {z : ι → X → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hz : ∀ i ∈ B, ∀ x, z i x = 2 ∨ z i x = -2*t i)
    (hs : ∑ i ∈ B, t i ≤ C) (k : ℕ) (x : X) :
    |pass B z x - partialPass B k z x| ≤ excess B k t C z x := by
  let b := fun i => 1/2 * (z i x + 4*t i)
  have ha : ∀ i ∈ B, |(-1/2 : ℝ) * z i x| ≤ b i := by
    intro i hi
    unfold b
    rcases hz i hi x with e|e <;> rw [abs_le, e] <;> constructor <;> linarith [ht i]
  have h : ∀ i ∈ B, |1 + (-1/2 : ℝ) * z i x| ≤ 1 + t i := by
    intro i hi
    rcases hz i hi x with e|e <;> rw [abs_le, e] <;> constructor <;> linarith [ht i]
  apply (truncSum_error ha (fun i _ => ht i) h k).trans
  have h₁ := (Real.prod_one_add_le_exp_sum B ht).trans (Real.exp_le_exp.mpr hs)
  have h₂ := layer_nonneg (s := B) (a := b)
    (fun i hi => (abs_nonneg _).trans (ha i hi)) k
  apply (mul_le_mul_of_nonneg_right h₁ h₂).trans
  unfold b excess
  rw [layer_mul_const, mul_assoc]

end Erdos89.Sieve
end
end


/- Block -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

variable {ι X : Type*} {B : Finset ι} {z : ι → X → ℝ} {t w : ι → ℝ}
    {C H : ℝ} {k : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_le (hh : 0 ≤ H) (hw : ∀ i ∈ B, w i ≤ H) {u : Finset ι}
    (hu : u ⊆ B) (hc : u.card ≤ k) :
    ∑ i ∈ u, w i ≤ (k : ℝ) * H := by
  calc
    _ ≤ ∑ _i ∈ u, H := sum_le_sum (fun i hi => hw i (hu hi))
    _ = u.card * H := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem partialPass_poly (hh : 0 ≤ H) (hw : ∀ i ∈ B, w i ≤ H) (hk : 0 < k) :
    Poly z w B (k * H) 1 1 (partialPass B k z) := by
  refine ⟨fun u => if u.card < k then (-1/2 : ℝ) ^ u.card else 0,by simp [hk],?_,?_,?_⟩
  · intro u _
    dsimp only
    split
    · rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (by norm_num)
    · norm_num
  · intro u hu h
    exact weight_le hh hw hu (le_of_lt (by by_contra he; simp [he] at h))
  · intro x
    unfold partialPass truncSum
    refine sum_congr rfl fun u _ => ?_
    simp only [term, prod_mul_distrib,prod_const,ite_mul,zero_mul]

section
variable [DecidableEq ι]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def completion (B : Finset ι) (k : ℕ) (t : ι → ℝ) (u : Finset ι) : ℝ :=
  ∑ s ∈ (B.powersetCard k).filter (u ⊆ ·), ∏ i ∈ s \ u, 4*t i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem completion_nonneg (ht : ∀ i, 0 ≤ t i) (u : Finset ι) :
    0 ≤ completion B k t u :=
  sum_nonneg (fun _ _ => prod_nonneg fun i _ => mul_nonneg (by norm_num) (ht i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem completion_small (ht : ∀ i, 0 ≤ t i) (hs : ∑ i ∈ B, t i ≤ C)
    (u : Finset ι) : completion B k t u ≤ Real.exp (4*C) := by
  let S := (B.powersetCard k).filter (u ⊆ ·)
  have hi : Set.InjOn (fun s => s \ u) (S : Set (Finset ι)) := by
    intro a ha b hb e
    calc
      a = a \ u ∪ u := (sdiff_union_of_subset (mem_filter.mp ha).2).symm
      _ = b \ u ∪ u := congrArg (· ∪ u) e
      _ = b := sdiff_union_of_subset (mem_filter.mp hb).2
  have hsub : S.image (fun s => s \ u) ⊆ B.powerset := by
    intro s h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (sdiff_subset.trans (mem_powersetCard.mp (mem_filter.mp hv).1).1)
  calc
    completion B k t u = ∑ s ∈ S.image (fun s => s \ u), ∏ i ∈ s, 4*t i :=
      by rw [sum_image hi]; rfl
    _ ≤ ∑ s ∈ B.powerset, ∏ i ∈ s, 4*t i := sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => prod_nonneg (fun i _ => mul_nonneg (by norm_num) (ht i)))
    _ = ∏ i ∈ B, (1+4*t i) := (prod_one_add B).symm
    _ ≤ Real.exp (∑ i ∈ B, 4*t i) := Real.prod_one_add_le_exp_sum B
      (fun i => mul_nonneg (by norm_num) (ht i))
    _ ≤ _ := Real.exp_le_exp.mpr (by rw [← mul_sum]; linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem completion_card {u : Finset ι} (h : completion B k t u ≠ 0) : u.card ≤ k := by
  by_contra hc
  apply h
  apply sum_eq_zero
  intro s h
  obtain ⟨hs,hus⟩ := mem_filter.mp h
  exact (hc ((card_le_card hus).trans_eq (mem_powersetCard.mp hs).2)).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem completion_expansion (B : Finset ι) (k : ℕ) (x : X) :
    layer B k (fun i => z i x + 4*t i) =
      ∑ u ∈ B.powerset, completion B k t u * term z u x := by
  have eq (s u : Finset ι) :
      s ∈ B.powersetCard k ∧ u ∈ s.powerset ↔
        s ∈ (B.powersetCard k).filter (u ⊆ ·) ∧ u ∈ B.powerset := by
    simp only [mem_powersetCard,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h,h.2.trans h.1.1⟩,fun h => h.1⟩
  calc
    _ = ∑ s ∈ B.powersetCard k, ∑ u ∈ s.powerset,
          (∏ i ∈ s \ u, 4*t i) * term z u x := by
      apply sum_congr rfl
      intro s _
      rw [prod_add]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      rw [sum_comm' eq]
      simp only [completion,sum_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem excess_poly (ht : ∀ i, 0 ≤ t i) (hs : ∑ i ∈ B, t i ≤ C)
    (hh : 0 ≤ H) (hw : ∀ i ∈ B, w i ≤ H) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ Poly z w B (k*H) (Real.exp (5*C) * (1/2)^k) c
      (excess B k t C z) := by
  have hl : Poly z w B (k*H) (Real.exp (4*C)) (completion B k t ∅)
      (fun x => layer B k (fun i => z i x + 4*t i)) := by
    refine ⟨completion B k t,rfl,?_,?_,completion_expansion B k⟩
    · intro u _
      rw [abs_of_nonneg (completion_nonneg ht _)]
      exact completion_small ht hs _
    · exact fun _ hu h => weight_le hh hw hu (completion_card h)
  let r : ℝ := Real.exp C * (1/2)^k
  have h : 0 ≤ r := by unfold r; positivity
  have hm : |r| * Real.exp (4*C) = Real.exp (5*C) * (1/2)^k := by
    rw [abs_of_nonneg h,show 5*C = C + 4*C by ring,Real.exp_add]
    unfold r
    ring
  refine ⟨r * completion B k t ∅,mul_nonneg h (completion_nonneg ht _),?_⟩
  rw [← hm]
  exact hl.const_mul r

end
end Erdos89.Sieve
end
end


/- SieveBlocks -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

variable {ι X : Type*} {B D : Finset ι} {z : ι → X → ℝ} {t w : ι → ℝ}
    {C H L L' r r' : ℝ} {k : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Sieved (z : ι → X → ℝ) (w : ι → ℝ) (B : Finset ι) (L r : ℝ) : Prop :=
  ∃ (u e : X → ℝ) (a b : ℝ), 1 ≤ a ∧
    Poly z w B L (Real.exp r) a u ∧ Poly z w B L (2*r*Real.exp r) b e ∧
    ∀ x, 0 ≤ pass B z x ∧ pass B z x ≤ u x ∧ u x - pass B z x ≤ e x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Sieved.increase (h : Sieved z w B L r) (hl : L ≤ L') :
    Sieved z w B L' r := by
  obtain ⟨u,e,a,b,ha,hu,he,h⟩ := h
  exact ⟨u,e,a,b,ha,hu.mono hl le_rfl,he.mono hl le_rfl,h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Sieved.empty (z : ι → X → ℝ) (w : ι → ℝ) (hl : 0 ≤ L) (hr : 0 ≤ r) :
    Sieved z w ∅ L r := by
  refine ⟨_,_,1,0,le_rfl,(Poly.empty z w 1).mono hl ?_,
    (Poly.empty z w 0).mono hl ?_,fun x => ?_⟩
  · simpa using Real.one_le_exp hr
  · rw [abs_zero]
    positivity
  · simp [pass]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Sieved.union [DecidableEq ι] (hB : Sieved z w B L r)
    (hD : Sieved z w D L' r') (hd : Disjoint B D) :
    Sieved z w (B ∪ D) (L+L') (r+r') := by
  obtain ⟨u,e,a,b,ha,hu,he,h⟩ := hB
  obtain ⟨v,f,c,d,hc,hv,hf,h'⟩ := hD
  have h₁ := hu.mul hv hd
  have h₂ := ((he.mul hv hd).add (hu.mul hf hd))
  rw [← Real.exp_add] at h₁
  rw [show 2 * r * Real.exp r * Real.exp r' + Real.exp r * (2 * r' * Real.exp r') =
    2 * (r+r') * Real.exp (r+r') by rw [Real.exp_add]; ring] at h₂
  refine ⟨_,_,_,_,one_le_mul_of_one_le_of_one_le ha hc,h₁,h₂,fun x => ?_⟩
  obtain ⟨hb,hbu,hbe⟩ := h x
  obtain ⟨hd',hdv,hdf⟩ := h' x
  have hp : pass (B ∪ D) z x = pass B z x * pass D z x := prod_union hd
  rw [hp]
  refine ⟨mul_nonneg hb hd',mul_le_mul hbu hdv hd' (hb.trans hbu),?_⟩
  calc
    _ = (u x - pass B z x) * v x + pass B z x * (v x - pass D z x) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hbe (hd'.trans hdv))
      (mul_le_mul hbu hdf (sub_nonneg.mpr hdv) (hb.trans hbu))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sieve_block [DecidableEq ι] (ht : ∀ i, 0 ≤ t i)
    (hz : ∀ i ∈ B, ∀ x, z i x = 2 ∨ z i x = -2*t i)
    (hs : ∑ i ∈ B, t i ≤ C) (hh : 0 ≤ H) (hw : ∀ i ∈ B, w i ≤ H)
    (hk : 0 < k) :
    Sieved z w B (k*H) (Real.exp (5*C) * (1/2)^k) := by
  let δ := Real.exp (5*C) * (1/2)^k
  have hδ : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨c,hc,he⟩ := excess_poly (z := z) ht hs hh hw k
  have hu := (partialPass_poly hh hw hk).add he
  have h₂ := he.const_mul 2
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₂
  refine ⟨_,_,_,_,le_add_of_nonneg_right hc,
    hu.mono le_rfl (by rw [add_comm]; exact Real.add_one_le_exp _),
    h₂.mono le_rfl (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hδ)),?_⟩
  intro x
  have err := abs_le.mp (block_error ht hz hs k x)
  refine ⟨?_,by linarith only [err.2],by linarith only [err.1]⟩
  apply prod_nonneg
  intro i hi
  rcases hz i hi x with e|e <;> rw [e] <;> linarith [ht i]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def MassBound (w t : ι → ℝ) (B : Finset ι) (C : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ S ⊆ B, (∀ i ∈ S, h/2 < w i ∧ w i ≤ h) →
    ∑ i ∈ S, t i ≤ C

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sieve_blocks (ht : ∀ i, 0 ≤ t i)
    (hz : ∀ i ∈ B, ∀ x, z i x = 2 ∨ z i x = -2*t i)
    (hs : MassBound w t B C) (hh : 0 ≤ H) (hw : ∀ i ∈ B, 0 < w i ∧ w i ≤ H)
    (hk : 0 < k) :
    Sieved z w B (2*(k+1 : ℝ)*H) (2 * (Real.exp (5*C) * (1/2)^k)) := by
  classical
  induction B using Finset.strongInductionOn generalizing H k with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|hb
    · exact Sieved.empty z w (by positivity) (by positivity)
    obtain ⟨i,hi,hmax⟩ := B.exists_max_image w hb
    let T := B.filter fun j => w i / 2 < w j
    let S := B.filter fun j => ¬ w i / 2 < w j
    have hp := (hw i hi).1
    have hT : T ⊆ B := filter_subset .. 
    have hS : S ⊆ B := filter_subset ..
    have hdis : Disjoint T S := disjoint_left.mpr fun j hj hj' =>
      (mem_filter.mp hj').2 (mem_filter.mp hj).2
    have he : T ∪ S = B := filter_union_filter_not_eq _ _
    have hlt : S ⊂ B := filter_ssubset.mpr ⟨i,hi,not_not.mpr (half_lt_self hp)⟩
    have h₁ := sieve_block ht (fun j hj => hz j (hT hj))
      (hs (w i) hp T hT (fun j hj => ⟨(mem_filter.mp hj).2,hmax j (hT hj)⟩))
      hp.le (fun j hj => hmax j (hT hj)) hk
    have h₂ := ih S hlt (H := w i / 2) (k := k+1) (fun j hj => hz j (hS hj))
      (fun h hpos U hu => hs h hpos U (hu.trans hS))
      (by positivity) (fun j hj => ⟨(hw j (hS hj)).1,le_of_not_gt (mem_filter.mp hj).2⟩)
      (by omega)
    have both := h₁.union h₂ hdis
    rw [he, pow_succ, show Real.exp (5*C) * ((1:ℝ)/2)^k +
        2 * (Real.exp (5*C) * (((1:ℝ)/2)^k * (1/2))) =
          2 * (Real.exp (5*C) * (1/2)^k) by ring] at both
    apply both.increase
    push_cast
    calc
      _ = 2 * (k + 1 : ℝ) * w i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw i hi).2 (by positivity)

end Erdos89.Sieve
end
end


/- SieveAverage -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

variable {ι X : Type*} {B : Finset ι} {z K : ι → X → ℝ} {w t : ι → ℝ}
    {c M L r C H δ : ℝ} {f : X → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def short (B : Finset ι) (w : ι → ℝ) (L : ℝ) : Finset (Finset ι) :=
  B.powerset.filter fun s => ∑ i ∈ s, w i ≤ L

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_short {s : Finset ι} :
    s ∈ short B w L ↔ s ⊆ B ∧ ∑ i ∈ s, w i ≤ L := by simp [short]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def moments [DecidableEq ι] (B : Finset ι) (w : ι → ℝ) (L : ℝ) (z : ι → X → ℝ)
    (A : Finset X) :=
  ∑ s ∈ (short B w L).erase ∅, |∑ x ∈ A, term z s x|

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem moments_nonneg [DecidableEq ι] (A : Finset X) : 0 ≤ moments B w L z A :=
  sum_nonneg fun _ _ => abs_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Poly.const_bound (p : Poly z w B L M c f) : |c| ≤ M := by
  obtain ⟨a,rfl,ha,_⟩ := p
  exact ha ∅ (empty_subset _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Poly.estimate [DecidableEq ι] (p : Poly z w B L M c f) (hl : 0 ≤ L)
    (A : Finset X) :
    |(∑ x ∈ A, f x) - c * A.card| ≤ M * moments B w L z A := by
  obtain ⟨a,h0,hm,hcost,he⟩ := p
  have h0' : (∅ : Finset ι) ∈ short B w L := mem_short.mpr ⟨empty_subset _,by simpa using hl⟩
  have htrunc : ∑ x ∈ A, f x =
      ∑ s ∈ short B w L, a s * ∑ x ∈ A, term z s x := by
    simp_rw [he]
    rw [sum_comm]
    simp only [← mul_sum]
    exact (sum_filter_of_ne (fun s hs h =>
      hcost s (mem_powerset.mp hs) (left_ne_zero_of_mul h))).symm
  rw [htrunc, ← sum_erase_add _ _ h0']
  simp only [h0,term_empty,sum_const,nsmul_eq_mul,mul_one,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs ..).trans
  unfold moments
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hm s (mem_short.mp (mem_of_mem_erase hs)).1) (abs_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Sieved.average [DecidableEq ι] (h : Sieved z w B L r)
    (hl : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 1/8) (A : Finset X) :
    (A.card : ℝ) / 2 - 3 * moments B w L z A ≤ ∑ x ∈ A, pass B z x ∧
      ∑ x ∈ A, pass B z x ≤ 2 * A.card + 2 * moments B w L z A := by
  obtain ⟨u,e,a,b,ha,hu,he,h⟩ := h
  have eu := abs_le.mp (hu.estimate hl A)
  have ee := le_of_abs_le (he.estimate hl A)
  have hexp : Real.exp r ≤ 2 := by
    apply (Real.exp_bound_div_one_sub_of_interval hr (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    linarith
  have herr : 2 * r * Real.exp r ≤ 1/2 := by
    nlinarith only [hr, hr',mul_le_mul_of_nonneg_left hexp hr]
  have hm : 0 ≤ moments B w L z A := moments_nonneg A
  have hn : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hmu := mul_le_mul_of_nonneg_right hexp hm
  have hme := mul_le_mul_of_nonneg_right herr hm
  have hne := mul_le_mul_of_nonneg_right ((le_of_abs_le he.const_bound).trans herr) hn
  have hnu := mul_le_mul_of_nonneg_right ((le_of_abs_le hu.const_bound).trans hexp) hn
  constructor
  · have hlow : (∑ x ∈ A, u x) - ∑ x ∈ A, pass B z x ≤ ∑ x ∈ A, e x := by
      rw [← sum_sub_distrib]
      exact sum_le_sum fun x _ => (h x).2.2
    have hna := mul_le_mul_of_nonneg_right ha hn
    linarith only [eu.1,ee,hmu,hme,hne,hna,hlow,hm]
  · apply (sum_le_sum (s := A) (f := pass B z) (g := u) fun x _ => (h x).2.1).trans
    linarith only [eu.2,hmu,hnu]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem choose_cutoff (C : ℝ) :
    ∃ k : ℕ, 0 < k ∧ 2 * (Real.exp (5*C) * (1/2)^k) ≤ 1/8 := by
  have hp := Real.exp_pos (5*C)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < 1 / (16 * Real.exp (5*C)) by positivity)
    (show (1:ℝ)/2 < 1 by norm_num)
  refine ⟨n+1,by omega,?_⟩
  rw [lt_div_iff₀ (by positivity)] at hn
  rw [pow_succ]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sieve_average [DecidableEq ι] (ht : ∀ i, 0 ≤ t i)
    (hz : ∀ i ∈ B, ∀ x, z i x = 2 ∨ z i x = -2*t i)
    (hs : MassBound w t B C) (hh : 0 ≤ H) (hw : ∀ i ∈ B, 0 < w i ∧ w i ≤ H)
    {k : ℕ} (hk : 0 < k) (hk' : 2 * (Real.exp (5*C) * (1/2)^k) ≤ 1/8)
    (hl : 2 * ((k:ℝ)+1) * H ≤ L) (A : Finset X) :
    (A.card : ℝ) / 2 - 3 * moments B w L z A ≤ ∑ x ∈ A, pass B z x ∧
      ∑ x ∈ A, pass B z x ≤ 2 * A.card + 2 * moments B w L z A :=
  ((sieve_blocks ht hz hs hh hw hk).increase hl).average
    (le_trans (by positivity) hl) (by positivity) hk' A

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem moments_scale [DecidableEq ι] (ht : ∀ i ∈ B, 0 ≤ 2*t i ∧ 2*t i ≤ δ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (K : ι → X → ℝ) (A : Finset X) (w : ι → ℝ) (L : ℝ) :
    moments B w L (fun i x => 2*t i * K i x) A ≤
      δ * ∑ s ∈ short B w L, |∑ x ∈ A, term K s x| := by
  unfold moments
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset ∅ _)
    (fun _ _ _ => mul_nonneg hd (abs_nonneg _)))
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hmem⟩ := mem_erase.mp hs
  have hsub := (mem_short.mp hmem).1
  have hp : 0 ≤ ∏ i ∈ s, 2*t i := prod_nonneg fun i hi => (ht i (hsub hi)).1
  have hq : (∏ i ∈ s, 2*t i) ≤ δ := by
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
    calc
      _ ≤ ∏ i ∈ ({j} : Finset ι), 2*t i :=
        prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr hj)
          (fun i hi => (ht i (hsub hi)).1) (fun i hi _ => (ht i (hsub hi)).2.trans hd')
      _ ≤ _ := by rw [prod_singleton]; exact (ht j (hsub hj)).2
  have he (x : X) : term (fun i x => 2*t i * K i x) s x =
      (∏ i ∈ s, 2*t i) * term K s x := prod_mul_distrib
  simp_rw [he]
  rw [← mul_sum, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

end Erdos89.Sieve
end
end


/- IdealCount -/
section
noncomputable section
open Finset NumberField IsDedekindDomain Filter
open scoped Classical nonZeroDivisors Topology

namespace Erdos89.Lattice

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev NZ (K : Type) [Field K] [NumberField K] := ↥(Ideal (𝓞 K))⁰

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def sizeI (I : NZ K) : ℝ := Ideal.absNorm (I : Ideal (𝓞 K))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem one_le_sizeI (I : NZ K) : 1 ≤ sizeI I := by
  unfold sizeI
  exact_mod_cast (show 1 ≤ Ideal.absNorm I.val from Ideal.absNorm_pos_of_nonZeroDivisors I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sizeI_pos (I : NZ K) : 0 < sizeI I := one_pos.trans_le (one_le_sizeI I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem sizeI_one (K : Type) [Field K] [NumberField K] :
    sizeI (1 : NZ K) = 1 := by simp [sizeI]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sizeI_mul (I J : NZ K) : sizeI (I*J) = sizeI I * sizeI J := by
  simp only [sizeI,Submonoid.coe_mul,map_mul,Nat.cast_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finite_ideals (K : Type) [Field K] [NumberField K] (X : ℝ) :
    {I : NZ K | sizeI I ≤ X}.Finite := by
  apply (Ideal.finite_setOfPred_absNorm_le₀ (S := 𝓞 K) ⌈X⌉₊).subset
  intro I hI
  exact Nat.cast_le (α := ℝ) |>.mp ((show sizeI I ≤ X from hI).trans (Nat.le_ceil _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def ideals (K : Type) [Field K] [NumberField K] (X : ℝ) := (finite_ideals K X).toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem mem_ideals {X : ℝ} {I : NZ K} : I ∈ ideals K X ↔ sizeI I ≤ X :=
  Set.Finite.mem_toFinset _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ideals_mono (K : Type) [Field K] [NumberField K] {X Y : ℝ} (h : X ≤ Y) :
    ideals K X ⊆ ideals K Y := fun _ hi => mem_ideals.mpr ((mem_ideals.mp hi).trans h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ideals_limit (K : Type) [Field K] [NumberField K] :
    Tendsto (fun x : ℝ => ((ideals K x).card : ℝ) / x) atTop (𝓝 (dedekindZeta_residue K)) := by
  have hc (x : ℝ) : (ideals K x).card = Nat.card {I : NZ K // sizeI I ≤ x} := by
    exact ((Nat.card_coe_set_eq _).trans (Set.ncard_eq_toFinset_card _ (finite_ideals K x))).symm
  simp_rw [hc]
  exact NumberField.Ideal.tendsto_norm_le_div_atTop₀ K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ideal_bounds (K : Type) [Field K] [NumberField K] :
    ∃ a b : ℝ, 0 < a ∧ 1 ≤ b ∧ ∀ X : ℝ, 1 ≤ X →
      a*X ≤ ((ideals K X).card : ℝ) ∧ ((ideals K X).card : ℝ) ≤ b*X := by
  let c := dedekindZeta_residue K
  have hc : 0 < c := dedekindZeta_residue_pos _
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp ((ideals_limit K).eventually
    (Ioo_mem_nhds (show c/2 < c by linarith) (show c < c+1 by linarith)))
  let D := max X₀ 1
  have hd : 1 ≤ D := le_max_right ..
  have hd' : 0 < D := one_pos.trans_le hd
  refine ⟨min (c/2) D⁻¹, max (c+1) ((ideals K D).card : ℝ),
    lt_min (half_pos hc) (by positivity), (show 1 ≤ c+1 by linarith).trans (le_max_left ..),?_⟩
  intro X hX
  have hp := one_pos.trans_le hX
  by_cases hh : D ≤ X
  · obtain ⟨h₁,h₂⟩ := hX₀ X ((le_max_left ..).trans hh)
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) hp.le).trans ((lt_div_iff₀ hp).mp h₁).le,
      ((div_lt_iff₀ hp).mp h₂).le.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le)⟩
  · have h1 : 1 ≤ ((ideals K X).card : ℝ) := by
      exact_mod_cast (show 1 ≤ (ideals K X).card from card_pos.mpr
        ⟨1,mem_ideals.mpr (by simpa using hX)⟩)
    constructor
    · refine le_trans ?_ h1
      apply (mul_le_mul_of_nonneg_right (min_le_right ..) hp.le).trans
      rw [inv_mul_le_iff₀ hd',mul_one]
      exact le_of_not_ge hh
    · apply (Nat.cast_le.mpr (card_le_card (ideals_mono K (le_of_not_ge hh)))).trans
      exact (le_max_right ..).trans (le_mul_of_one_le_right
        (le_trans (Nat.cast_nonneg _) (le_max_right ..)) hX)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def primeSize (p : Place K) : ℝ := Ideal.absNorm p.asIdeal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem one_lt_primeSize (p : Place K) : 1 < primeSize p := by
  unfold primeSize
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem two_le_primeSize (p : Place K) : 2 ≤ primeSize p := by
  unfold primeSize
  exact_mod_cast (show 2 ≤ Ideal.absNorm p.asIdeal from
    NumberField.HeightOneSpectrum.one_lt_absNorm p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primeSize_pos (p : Place K) : 0 < primeSize p := one_pos.trans (one_lt_primeSize p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def primeNZ (p : Place K) : NZ K := ⟨p.asIdeal,mem_nonZeroDivisors_iff_ne_zero.mpr p.prime.ne_zero⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem sizeI_primeNZ (p : Place K) : sizeI (primeNZ p) = primeSize p := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem normQ_eq (e : Place K → ℕ) (p : Place K) : normQ e p = primeSize p ^ e p := by
  simp only [normQ,modulus,primeSize,map_pow,Nat.cast_pow]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def code (e : Place K → ℕ) (S : Finset (Place K)) : NZ K :=
  ⟨∏ p ∈ S, modulus e p,mem_nonZeroDivisors_iff_ne_zero.mpr
    (prod_ne_zero_iff.mpr fun p _ => modulus_ne_zero e p)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sizeI_code (e : Place K → ℕ) (S : Finset (Place K)) :
    sizeI (code e S) = ∏ p ∈ S, normQ e p := (prod_normQ e S).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dvd_code {e : Place K → ℕ} (he : ∀ p, 0 < e p) (S : Finset (Place K))
    (p : Place K) : p.asIdeal ∣ (code e S).val ↔ p ∈ S := by
  change p.asIdeal ∣ ∏ i ∈ S, modulus e i ↔ _
  rw [p.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hdiv⟩
    have h : p = q := by
      by_contra hne
      exact p.prime.not_isUnit ((p.isCoprime_of_ne q hne).isUnit_of_dvd (p.prime.dvd_of_dvd_pow hdiv))
    exact h.symm ▸ hq
  · exact fun hp => ⟨p,hp,dvd_pow_self _ (he p).ne'⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem code_injective {e : Place K → ℕ} (he : ∀ p, 0 < e p) : Function.Injective (code e) := by
  intro S T h
  ext p
  rw [← dvd_code he,← dvd_code he,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem log_sizeI_code (e : Place K → ℕ) (S : Finset (Place K)) :
    Real.log (sizeI (code e S)) = ∑ p ∈ S, Real.log (normQ e p) := by
  rw [sizeI_code,Real.log_prod (fun p _ => (normQ_pos e p).ne')]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem short_size {e : Place K → ℕ} {B S : Finset (Place K)} {Q : ℝ}
    (hq : 0 < Q) (h : S ∈ Sieve.short B (fun p => Real.log (normQ e p)) (Real.log Q)) :
    sizeI (code e S) ≤ Q := by
  rw [← Real.log_le_log_iff (sizeI_pos _) hq,log_sizeI_code]
  exact (Sieve.mem_short.mp h).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_short {e : Place K → ℕ} (he : ∀ p, 0 < e p) (B : Finset (Place K))
    {Q : ℝ} (hq : 0 < Q) :
    (Sieve.short B (fun p => Real.log (normQ e p)) (Real.log Q)).card ≤ (ideals K Q).card :=
  card_le_card_of_injOn (code e) (fun _ h => mem_ideals.mpr (short_size hq h))
    (code_injective he).injOn

end Erdos89.Lattice
end
end


/- Thickening -/
section
noncomputable section
open Finset NumberField
open scoped Classical

namespace Erdos89.Lattice

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem thin_increment (f : ℕ → ℝ) (h : 0 ≤ f 0) {m : ℕ} (hm : 0 < m) :
    ∃ i < m, (m : ℝ) * (f (i+1) - f i) ≤ f m := by
  have hsum : (∑ i ∈ range m, (m:ℝ) * (f (i+1)-f i)) ≤
      ∑ _i ∈ range m, f m := by
    rw [← mul_sum,sum_range_sub,sum_const,card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ h) (Nat.cast_nonneg _)
  obtain ⟨i,hi,he⟩ := exists_le_of_sum_le ⟨0,mem_range.mpr hm⟩ hsum
  exact ⟨i,mem_range.mp hi,he⟩

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def outerConstant (K : Type) [Field K] [NumberField K] (C : ℝ) :=
  (2 * (C + 2 * width K) + 1) ^ Module.finrank ℚ K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem one_le_outerConstant (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    1 ≤ outerConstant K C :=
  one_le_pow₀ (by linarith [width_nonneg K])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem averaging_set (K : Type) [Field K] [NumberField K] {C Q : ℝ} (hc : 0 ≤ C)
    (hq : 1 ≤ Q) {n : ℕ} (hn : 0 < n) (hs : Q^6 ≤ scale (Module.finrank ℚ K) n) :
    ∃ U V : Finset (𝓞 K),
      box K (C * scale (Module.finrank ℚ K) n) ⊆ U ∧ U ⊆ V ∧
      (∀ y ∈ box K (width K * Q^2), ∀ x ∈ U, x+y ∈ V) ∧
      (U.card : ℝ) ≤ outerConstant K C * n ∧
      Q^4 * ((V.card : ℝ) - U.card) ≤ outerConstant K C * n := by
  let R := scale (Module.finrank ℚ K) n
  let W := width K * Q^2
  let m := ⌈Q^4⌉₊
  have hq' : 0 < Q := one_pos.trans_le hq
  have hw := width_nonneg K
  have hw' : 0 ≤ W := mul_nonneg hw (sq_nonneg _)
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hcost : (m : ℝ) * W ≤ (2*width K) * R := by
    have hh : (m : ℝ) ≤ 2 * Q^4 :=
      (Nat.ceil_lt_add_one (by positivity : 0 ≤ Q^4)).le.trans (by linarith [one_le_pow₀ (n:=4) hq])
    calc
      _ ≤ 2 * Q^4 * W := mul_le_mul_of_nonneg_right hh hw'
      _ = (2 * width K) * Q^6 := by unfold W; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  let F (i : ℕ) := box K (C*R + i*W)
  have hmono : Monotone F := by
    intro i j hij
    apply box_mono
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hw')
  have hmax : ((F m).card : ℝ) ≤ outerConstant K C * n := by
    have hsub : F m ⊆ box K ((C+2*width K)*R) := by
      apply box_mono
      rw [add_mul]
      exact add_le_add le_rfl hcost
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      (card_scaled_box K (show 0 ≤ C+2*width K by positivity) hn)
  obtain ⟨i,hi,hthin⟩ := thin_increment (fun j => ((F j).card : ℝ)) (Nat.cast_nonneg _) hm
  have huv := hmono (show i ≤ i+1 by omega)
  refine ⟨F i,F (i+1),?_,huv,?_,(Nat.cast_le.mpr (card_le_card (hmono hi.le))).trans hmax,?_⟩
  · apply box_mono
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hw')
  · intro y hy x hx
    have he : C*R + (i:ℝ)*W + width K * Q^2 = C*R + ((i+1:ℕ):ℝ)*W := by
      push_cast
      unfold W
      ring
    exact box_mono he.le (add_box hx hy)
  · exact (mul_le_mul_of_nonneg_right (Nat.le_ceil _)
      (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card huv)))).trans (hthin.trans hmax)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sizeI_code_union (e : Place K → ℕ) (S T : Finset (Place K)) :
    sizeI (code e (S ∪ T)) ≤ sizeI (code e S) * sizeI (code e T) := by
  apply le_trans (le_mul_of_one_le_right (sizeI_pos _).le (one_le_sizeI (code e (S ∩ T))))
  simp only [sizeI_code]
  exact (prod_union_inter (f := normQ e)).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sizeI_pair_small {Q : ℝ} (hq : 0 < Q) {e : Place K → ℕ} {B S T : Finset (Place K)}
    (hs : S ∈ Sieve.short B (fun p => Real.log (normQ e p)) (Real.log Q))
    (ht : T ∈ Sieve.short B (fun p => Real.log (normQ e p)) (Real.log Q)) :
    sizeI (code e (S ∪ T)) ≤ Q^2 := by
  rw [sq]
  exact (sizeI_code_union e S T).trans (mul_le_mul (short_size hq hs) (short_size hq ht)
    (sizeI_pos _).le hq.le)

end Erdos89.Lattice
end
end


/- Bessel -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem quad {E m M : ℝ} (hm : 0 ≤ m) (h : m ≤ M)
    (he : E ^ 2 ≤ m * (M * E + M * m^2)) : E ≤ 2 * M * m := by
  by_contra! hs
  have h₁ := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (hm.trans h) (sq_nonneg m))
  have h₂ := mul_pos (sub_pos.mpr hs)
    (show 0 < E + M * m by linarith [mul_nonneg (hm.trans h) hm])
  linarith only [h₁,h₂,he,sq_nonneg (M*m)]

section
variable {J R : Type*} {U A : Finset R} {I : Finset J} {τ : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private def signed (a : ℝ) := if 0 ≤ a then (1:ℝ) else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem abs_signed (a : ℝ) : |signed a| = 1 := by
  unfold signed
  split <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem signed_mul (a : ℝ) : signed a * a = |a| := by
  unfold signed
  split
  · rename_i h
    rw [one_mul,abs_of_nonneg h]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem sq_sum_bound [DecidableEq J] (g : J → R → ℝ) (b : J → ℝ)
    (hg : ∀ i ∈ I, ∀ j ∈ I,
      (∑ x ∈ U, g i x * g j x) ≤
        (if i = j then b i else 0) + τ) :
    (∑ x ∈ U, (∑ i ∈ I, g i x)^2) ≤ (∑ i ∈ I, b i) + I.card ^ 2 * τ := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ U, g i x * g j x := by
      simp only [sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((if i = j then b i else 0) + τ) :=
      sum_le_sum fun i hi => sum_le_sum (hg i hi)
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq,sum_const,nsmul_eq_mul]
      rw [sum_ite_of_true (fun i hi => hi),sq,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bessel_finite [DecidableEq J] (f : J → R → ℝ) (hu : A ⊆ U)
    (h : ∀ i ∈ I, ∀ j ∈ I,
      |∑ x ∈ U, f i x * f j x| ≤
        (if i = j then (U.card : ℝ) * |∑ x ∈ A, f i x| else 0) + τ)
    {M : ℝ} (hM : (U.card : ℝ) ≤ M) (he : (I.card : ℝ)^2 * τ ≤ M * A.card ^ 2) :
    (∑ i ∈ I, |∑ x ∈ A, f i x|) ≤ 2 * M * A.card := by
  let a := fun i => ∑ x ∈ A, f i x
  let g := fun i x => signed (a i) * f i x
  have hg : ∀ i ∈ I, ∀ j ∈ I, (∑ x ∈ U, g i x * g j x) ≤
      (if i = j then (U.card : ℝ) * |a i| else 0) + τ := by
    intro i hi j hj
    apply le_trans _ (h i hi j hj)
    simp only [g,mul_mul_mul_comm (signed (a i)) _ (signed (a j)),← mul_sum]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_signed,abs_signed,one_mul,one_mul]
  have hsum : (∑ i ∈ I, |a i|) = ∑ x ∈ A, ∑ i ∈ I, g i x := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    unfold g
    rw [← mul_sum]
    exact (signed_mul _).symm
  have hsize : (A.card : ℝ) ≤ M :=
    (Nat.cast_le.mpr (card_le_card hu)).trans hM
  apply quad (Nat.cast_nonneg _) hsize
  calc
    _ = (∑ x ∈ A, ∑ i ∈ I, g i x)^2 := congrArg (· ^ 2) hsum
    _ ≤ (A.card : ℝ) * ∑ x ∈ A, (∑ i ∈ I, g i x)^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (A.card : ℝ) * ∑ x ∈ U, (∑ i ∈ I, g i x)^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hu
        fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hb := sq_sum_bound g (fun i => U.card * |a i|) hg
      rw [← mul_sum] at hb
      exact hb.trans (add_le_add (mul_le_mul_of_nonneg_right hM
        (sum_nonneg fun _ _ => abs_nonneg _)) he)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem inner_estimate (A U : Finset R) (f g : R → R → ℝ) (b : R → R → ℝ)
    (h : ∀ x y, |(∑ z ∈ U, f x z * g y z) - b x y| ≤ τ) :
    |(∑ z ∈ U, (∑ x ∈ A, f x z) * ∑ y ∈ A, g y z) - ∑ x ∈ A, ∑ y ∈ A, b x y|
      ≤ (A.card : ℝ)^2 * τ := by
  have he : (∑ z ∈ U, (∑ x ∈ A, f x z) * ∑ y ∈ A, g y z) =
      ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ U, f x z * g y z := by
    simp only [sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ A, τ := by
      refine sum_le_sum fun x _ => ?_
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => h x y)
    _ = _ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bessel_kernels [DecidableEq J] (f : J → R × R → ℝ) (hu : A ⊆ U)
    (h : ∀ i ∈ I, ∀ j ∈ I, ∀ x y,
      |(∑ z ∈ U, f i (x,z) * f j (y,z)) -
        U.card * (if i = j then f i (x,y) else 0)| ≤ τ)
    {M : ℝ} (hM : (U.card : ℝ) ≤ M) (he : (I.card : ℝ)^2 * τ ≤ M) :
    (∑ i ∈ I, |∑ p ∈ A ×ˢ A, f i p|) ≤ 2 * M * A.card := by
  let F := fun i z => ∑ x ∈ A, f i (x,z)
  have eq (i : J) : ∑ p ∈ A ×ˢ A, f i p = ∑ z ∈ A, F i z :=
    (sum_product ..).trans sum_comm
  simp_rw [eq]
  apply bessel_finite F hu (τ := (A.card : ℝ)^2 * τ) _ hM
  · rw [mul_left_comm,mul_comm ((A.card : ℝ)^2)]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  intro i hi j hj
  have h' := inner_estimate A U (fun x z => f i (x,z)) (fun y z => f j (y,z))
    (fun x y => U.card * (if i = j then f i (x,y) else 0)) (h i hi j hj)
  have haux (a b c : ℝ) (h : |a-b| ≤ c) : |a| ≤ |b| + c := by
    have := abs_add_le b (a-b)
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add le_rfl h)
  apply (haux _ _ _ h').trans
  apply add_le_add_left
  split
  next hij =>
    simp only [hij,← mul_sum,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ U.card)]
    exact le_of_eq (congrArg (fun t : ℝ => U.card * |t|) (sum_comm))
  next _ => simp

end
end Erdos89.Sieve
end
end


/- LargeSieve -/
section
noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def level (e : Place K → ℕ) (B : Finset (Place K)) (Q : ℝ) :=
  short B (fun p => Real.log (normQ e p)) (Real.log Q)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def test (e : Place K → ℕ) := term (kernel (residue e))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem square_large_sieve (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ}, 0 < n → ∀ {Q : ℝ}, 1 ≤ Q →
      Q^6 ≤ scale (Module.finrank ℚ K) n → ∀ (e : Place K → ℕ), (∀ p, 0 < e p) →
      ∀ B (A : Finset (𝓞 K)), A ⊆ box K (C * scale (Module.finrank ℚ K) n) →
      ∑ S ∈ level e B Q, |∑ p ∈ A ×ˢ A, test e S p| ≤ D * n * A.card := by
  obtain ⟨a,b,-,hb,hcount⟩ := ideal_bounds K
  have hb' := one_le_pow₀ (n:=2) hb
  have hO := one_le_outerConstant K hc
  let c := 2*b^2*outerConstant K C
  have hO' : outerConstant K C ≤ c := le_mul_of_one_le_left (one_pos.le.trans hO) (by linarith)
  refine ⟨2*c,by linarith,?_⟩
  intro n hn Q hq hs e he B A ha
  have hq' := one_pos.trans_le hq
  obtain ⟨U,V,hu,huv,hv,hU,hthin⟩ := averaging_set K hc hq hn hs
  let I := level e B Q
  have hI : (I.card : ℝ) ≤ b*Q :=
    (Nat.cast_le.mpr (card_short he B hq')).trans (hcount Q hq).2
  let τ := 2*((V.card:ℝ)-U.card)*Q^2
  have hτ : 0 ≤ τ := mul_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card huv)))) (sq_nonneg _)
  have he' : (I.card:ℝ)^2*τ ≤ c * n := by
    calc
      _ ≤ (b*Q)^2*τ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hI _) hτ
      _ = 2*b^2*(Q^4*((V.card:ℝ)-U.card)) := by unfold τ; ring
      _ ≤ 2*b^2*(outerConstant K C*n) :=
        mul_le_mul_of_nonneg_left hthin (by positivity)
      _ = c * n := by unfold c; ring
  have hM := hU.trans (mul_le_mul_of_nonneg_right hO' (Nat.cast_nonneg _))
  rw [mul_assoc 2 c (n : ℝ)]
  apply bessel_kernels (test e) (ha.trans hu) _ hM he'
  intro S hS T hT x y
  choose r hr hr' using exists_short_rep e (S ∪ T)
  have hr'' (j) : r j ∈ box K (width K * Q^2) := by
    apply box_mono _ (hr j)
    rw [← sizeI_code]
    exact mul_le_mul_of_nonneg_left (sizeI_pair_small hq' hS hT) (width_nonneg K)
  have hprod (s) (h : s ∈ I) : ∏ p ∈ s, (Fintype.card (Res e p):ℝ) ≤ Q := by
    simp_rw [card_res,← sizeI_code]
    exact short_size hq' h
  exact gram_bound (residue e) (residue_add e) r hr' huv
    (fun j => hv _ (hr'' j)) (hprod S hS) (hprod T hT) x y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_symm (e : Place K → ℕ) (S : Finset (Place K)) (x y : 𝓞 K) :
    test e S (x,y) = test e S (y,x) := by
  apply prod_congr rfl
  exact fun p _ => center_symm _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem polarize {α : Type} (f : α × α → ℝ) (hf : ∀ x y, f (x,y) = f (y,x))
    {A T : Finset α} (h : Disjoint A T) :
    2 * |∑ p ∈ A ×ˢ T, f p| ≤
      |∑ p ∈ (A ∪ T) ×ˢ (A ∪ T), f p| + |∑ p ∈ A ×ˢ A, f p| + |∑ p ∈ T ×ˢ T, f p| := by
  have hs : (∑ p ∈ T ×ˢ A, f p) = ∑ p ∈ A ×ˢ T, f p := by
    rw [sum_product_right,sum_product]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => hf y x
  have he : 2 * (∑ p ∈ A ×ˢ T, f p) =
      (∑ p ∈ (A ∪ T) ×ˢ (A ∪ T), f p) - (∑ p ∈ A ×ˢ A, f p) - (∑ p ∈ T ×ˢ T, f p) := by
    rw [two_mul,← hs]
    conv_lhs => lhs; rw [hs]
    simp only [sum_product,sum_union h,sum_add_distrib]
    ring
  rw [← abs_of_pos (show 0 < (2:ℝ) by norm_num), ← abs_mul,he]
  exact (abs_sub ..).trans (add_le_add (abs_sub ..) le_rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_sieve (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {n : ℕ}, 0 < n → ∀ {Q : ℝ}, 1 ≤ Q →
      Q^6 ≤ scale (Module.finrank ℚ K) n → ∀ (e : Place K → ℕ), (∀ p, 0 < e p) →
      ∀ B (A T : Finset (𝓞 K)), Disjoint A T → (A ∪ T).card ≤ n →
      A ∪ T ⊆ box K (C * scale (Module.finrank ℚ K) n) →
      ∑ S ∈ level e B Q, |∑ p ∈ A ×ˢ T, test e S p| ≤ D * n^2 := by
  obtain ⟨D,hD,h⟩ := square_large_sieve K hc
  refine ⟨D,hD,?_⟩
  intro n hn Q hq hs e he B A T hat hn' hsub
  specialize h hn hq hs e he B
  have h1 := h _ hsub
  have h2 := h _ (subset_union_left.trans hsub)
  have h3 := h _ (subset_union_right.trans hsub)
  have hp := sum_le_sum (s := level e B Q) (fun S _ => polarize (test e S) (test_symm e S) hat)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib] at hp
  have hn'' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hn')
    (mul_nonneg (one_pos.le.trans hD) (Nat.cast_nonneg n))
  rw [card_union_of_disjoint hat,Nat.cast_add] at h1 hn''
  linarith only [hp,h1,h2,h3,hn'']

end Erdos89.Lattice
end
end
