import Mathlib
import Conjectures.Erdos.P89.FilterLoss

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- MaxProjection -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def density (E : Finset α) (X : α → Space F) (N r : ℝ) (u : Space F) :=
  (r/N) * freq E X u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def compatible (E : Finset α) (X Y : α → Space F) (g : Moves F) (I : Finset ι) :=
  (E ×ˢ E).filter (fun p => Agrees I (g • (X p.1)) (Y p.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma density_nn (E : Finset α) (X : α → Space F) (hn : 0 < N) (hr : 0 < r) (x) :
    0 ≤ density E X N r x := mul_nonneg (by positivity) (freq_nonneg _ _ _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma density_sum (E : Finset α) (X : α → Space F) (N r : ℝ) (f : Space F → ℝ) :
    ∑ u, density E X N r u * f u = r/N * ∑ x ∈ E, f (X x) := by
  simp only [density,mul_assoc,← mul_sum]
  congr 1
  rw [← sum_fiberwise E X]
  refine sum_congr rfl fun u _ => ?_
  unfold freq
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma agrees_action (g : Moves F) (I : Finset ι) (x y : Space F) :
    Agrees I x y ↔ Agrees I (g • x) (g • y) := by
  constructor
  · intro h i hi
    rw [act_coord,act_coord,h i hi]
  · intro h i hi
    exact (MulAction.toPerm (g i)).injective (h i hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma look_density (E : Finset α) (Y : α → Space F) (N r : ℝ)
    (g : Moves F) (I : Finset ι) (x : Space F) :
    look I (pull g (density E Y N r)) x =
      r/N * ∑ y ∈ E, if Agrees I (g • x) (Y y) then (1:ℝ) else 0 := by
  let p := fun u => if Agrees I (g • x) u then (1:ℝ) else 0
  apply Eq.trans _ (density_sum E Y N r p)
  simp only [look,pull,sum_filter]
  apply Fintype.sum_equiv (MulAction.toPerm g)
  intro y
  change _ = density E Y N r (g • y) * p (g • y)
  simp only [p,← agrees_action,mul_ite,mul_zero,mul_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem projection_value (E : Finset α) (X Y : α → Space F) (N r : ℝ)
    (g : Moves F) (I : Finset ι) :
    probed I (density E X N r) (density E Y N r) g =
      (r/N)^2 * (compatible E X Y g I).card := by
  rw [probed,dot,density_sum,sq,mul_assoc]
  simp_rw [look_density,← mul_sum]
  unfold compatible
  rw [← sum_boole,sum_product]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma corr_value (E : Finset α) (X Y : α → Space F) (N r : ℝ) (g : Moves F) :
    corr (density E Y N r) (density E X N r) g =
      (r/N)^2 * (compatible E X Y g ∅).card := by
  rw [← probed_empty,projection_value]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma compatible_empty {p : α × α} :
    p ∈ compatible E X Y g ∅ ↔ p ∈ E ×ˢ E ∧ g • X p.1 = Y p.2 := by
  simp only [compatible,mem_filter,agrees_empty]
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Constant (X : α → Space F) (D : Finset α) (J : Finset ι) :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ i ∈ J, X x i = X y i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Limited (E : Finset α) (X : α → Space F) (J : Finset ι) (k B : ℝ) :=
  ∀ D ⊆ E, Constant X D J → D.card*k ≤ B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Limited.weaken {k k' B B' : ℝ} (h : Limited E X I k B)
    (h₁ : I ⊆ J) (h₂ : k' ≤ k) (h₃ : B ≤ B') : Limited E X J k' B' := by
  intro D hD hX
  exact (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)).trans ((h D hD
    (fun _ hx _ hy _ hi => hX _ hx _ hy _ (h₁ hi))).trans h₃)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Limited.sub {k B : ℝ} (h : Limited E X I k B) (hD : D ⊆ E) :
    Limited D X I k B := fun _ hd => h _ (hd.trans hD)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Limited.each (h : Limited E X univ r N) (u : Space F) :
    freq E X u * r ≤ N :=
  h (E.filter fun x => X x = u) (filter_subset ..) (fun _ hx _ hy i _ =>
    congrFun ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma compatible_bound (hE : (E.card:ℝ) ≤ N) (hn : 0 < N) (hr : 0 < r)
    (h : Limited E Y univ r N) (X : α → Space F) (g : Moves F) :
    ((compatible E X Y g ∅).card:ℝ) ≤ N^2/r := by
  have he : ∀ x ∈ compatible E X Y g ∅, Prod.fst x ∈ E :=
    fun p hp => (mem_product.mp (compatible_empty.mp hp).1).1
  rw [sq,mul_div_assoc]
  refine Spatial.count_by he hE (div_nonneg hn.le hr.le) ?_
  intro B hB hx
  rw [le_div_iff₀ hr]
  have hi : Set.InjOn Prod.snd ↑B := fun p hp q hq h => Prod.ext (hx _ hp _ hq) h
  rw [← card_image_of_injOn hi]
  apply h
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (compatible_empty.mp (hB hp)).1).2
  · intro x hu y hv i _
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    apply congrFun
    rw [← (compatible_empty.mp (hB hp)).2,← (compatible_empty.mp (hB hq)).2,hx p hp q hq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma density_block (hn : 0 < N) (hr : 0 < r) (E : Finset α) (X : α → Space F)
    (B : Finset (Space F)) :
    blockMass (density E X N r) B = r/N * (E.filter fun x => X x ∈ B).card := by
  have he := density_sum E X N r (fun u => if u ∈ B then (1:ℝ) else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul] at he
  unfold blockMass
  simpa only [abs_of_nonneg (density_nn E X hn hr _),mul_one] using he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma density_slice (hn : 0 < N) (hr : 0 < r)
    (h : Limited E X (univ.erase i) r (N*A)) :
    SliceBound (density E X N r) i A := by
  intro x
  let e := fun y : F i => x + Pi.single i y
  have hi : Function.Injective e := (add_right_injective x).comp (Pi.single_injective i)
  change ∑ y, |density E X N r (e y)| ≤ A
  rw [← sum_image (f:=fun y => |density E X N r y|) hi.injOn]
  rw [show (∑ y ∈ univ.image e, |density E X N r y|) = _ from density_block hn hr E X _,
    div_mul_eq_mul_div,div_le_iff₀ hn,mul_comm r,mul_comm A]
  refine h _ (filter_subset _ _) ?_
  intro a ha b hb j hj
  obtain ⟨u,_,hu⟩ := mem_image.mp (mem_filter.mp ha).2
  obtain ⟨v,_,hv⟩ := mem_image.mp (mem_filter.mp hb).2
  rw [← hu,← hv]
  simp [e,Pi.single_eq_of_ne (mem_erase.mp hj).1]
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

structure Bounds (E : Finset α) (X : α → Space F) (N r W A : ℝ) : Prop where
  card : (E.card:ℝ) ≤ N
  full : Limited E X univ r N
  fix : ∀ i, Limited E X {i} W (N*A)
  erase : ∀ i, Limited E X (univ.erase i) r (N*((ringChar (F i):ℝ)*A))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bounds.caps (h : Bounds E X N r W A)
    (hn : 0 < N) (hr : 0 < r) (hw : 0 < W) (ha : 1 ≤ A) :
    Caps (density E X N r) r W A := by
  intro B M ht
  let D := E.filter fun x => X x ∈ B
  have hs : D ⊆ E := filter_subset _ _
  have hb : ∀ x ∈ D, X x ∈ B := fun _ h => (mem_filter.mp h).2
  rw [density_block hn hr,div_mul_eq_mul_div,div_le_iff₀ hn,mul_comm r,mul_comm _ N]
  cases ht with
  | any =>
    have hc : (D.card:ℝ) ≤ N := (Nat.cast_le.mpr (card_le_card hs)).trans h.card
    exact (mul_le_mul_of_nonneg_right hc hr.le).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hr.le ha) hn.le)
  | one he =>
    have hh := h.full D hs (fun x hx y hy i _ => congrFun (he _ (hb x hx) _ (hb y hy)) i)
    rw [one_mul]
    exact hh.trans (le_mul_of_one_le_right hn.le ha)
  | fix i he =>
    have hh := h.fix i D hs (by
      intro x hx y hy j hj
      obtain rfl := mem_singleton.mp hj
      exact he _ (hb _ hx) _ (hb _ hy))
    rw [show N*(r/W*A) = (N*A)*r/W by ring,le_div_iff₀ hw,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh hr.le
  | rest i he =>
    exact h.erase i D hs (fun _ hx _ hy j hj =>
      he _ (hb _ hx) _ (hb _ hy) j (mem_erase.mp hj).1.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def redSlice (E : Finset α) (X Y : α → Space F) (N r H d : ℝ) :=
  (univ : Finset (Moves F)).filter (fun g =>
    N^2/(r*H) ≤ ((compatible E X Y g ∅).card:ℝ) ∧
      ∀ I : Finset ι, I.Nonempty →
        ((compatible E X Y g I).card:ℝ) ≤
          moduli F I * (((compatible E X Y g ∅).card:ℝ)/d))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma redSlice_count (hn : 0 < N) (hr : 0 < r) (hw : 0 < W)
    (ha : 10 ≤ A) (hh : 0 < Z) (hh' : Z ≤ A) (hu : Ready (Fintype.card ι) A W r)
    (hp : ∀ i, W ≤ (ringChar (F i):ℝ)) (hchar : Function.Injective (fun i => ringChar (F i)))
    (hd : 2*(5:ℝ)^Fintype.card ι ≤ d) (hd' : d ≤ A)
    (hx : Bounds E X N r W A) (hy : Bounds E Y N r W A) :
    ((redSlice E X Y N r Z d).card:ℝ) ≤ r * W^((1:ℝ)/100) := by
  refine affine_count hu ha hp hchar (hx.caps hn hr hw (by linarith))
    (density_nn _ _ hn hr) (hy.caps hn hr hw (by linarith)) (density_nn _ _ hn hr) hd hd' ?_
  intro g hg
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hg).2
  constructor
  · rw [corr_value]
    calc
      _ ≤ r/Z := div_le_div_of_nonneg_left hr.le hh hh'
      _ = (r/N)^2 * (N^2/(r*Z)) := by field_simp
      _ ≤ _ := by gcongr
  · intro I hi
    rw [projection_value,corr_value]
    refine (mul_le_mul_of_nonneg_left (h₂ I hi) (sq_nonneg _)).trans ?_
    exact le_of_eq (by ring)
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev partF (F : ι → Type*) (J : Finset ι) := fun i : J => F i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev down (X : α → Space F) (J : Finset ι) : α → Space (partF F J) := fun x i => X x i
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev pick (g : Moves F) (J : Finset ι) : Moves (partF F J) := fun i => g i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def fit (E : Finset α) (X Y : α → Space F) (g : Moves F) (J : Finset ι) :=
  (E ×ˢ E).filter fun p => ∀ i ∈ J, g i • X p.1 i = Y p.2 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma fit_down (E : Finset α) (X Y : α → Space F) (g : Moves F) (J : Finset ι) :
    compatible E (down X J) (down Y J) (pick g J) ∅ = fit E X Y g J := by
  ext p
  rw [compatible_empty,fit,mem_filter]
  simp only [funext_iff,act_coord,down,pick,Subtype.forall]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma fit_sublist (E : Finset α) (X Y : α → Space F) (g : Moves F)
    (J : Finset ι) (I : Finset J) :
    compatible E (down X J) (down Y J) (pick g J) I =
      fit E X Y g (J \ I.image Subtype.val) := by
  ext p
  rw [compatible,fit,mem_filter,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    exact h ⟨i,hi⟩ (fun he => hi' (mem_image_of_mem Subtype.val he))
  · intro h i hi
    exact h _ (mem_sdiff.mpr ⟨i.2,by
      intro he
      obtain ⟨j,hj,he⟩ := mem_image.mp he
      exact hi (Subtype.ext he ▸ hj)⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma down_limited {k B : ℝ} {D : Finset J} (h : Limited E X (D.image Subtype.val) k B) :
    Limited E (down X J) D k B := by
  intro U hu hc
  apply h _ hu
  intro x hx y hy i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact hc _ hx _ hy j hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma univ_down (J : Finset ι) : (univ : Finset J).image Subtype.val = J := by
  ext i
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma erase_down (J : Finset ι) (i : J) :
    ((univ : Finset J).erase i).image Subtype.val = J.erase i.val := by
  ext j
  simp only [mem_image,mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨fun e => hk (Subtype.ext e),k.2⟩
  · rintro ⟨h,h'⟩
    exact ⟨⟨j,h'⟩,fun e => h (congrArg Subtype.val e),rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma moduli_down (F : ι → Type*) [∀ i, Field (F i)] (J : Finset ι) (D : Finset J) :
    moduli (partF F J) D = moduli F (D.image Subtype.val) := by
  unfold moduli
  rw [prod_image Subtype.val_injective.injOn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma moduli_remove (F : ι → Type*) [∀ i, Field (F i)] (J : Finset ι) (D : Finset J) :
    moduli (partF F J) D * moduli F (J \ D.image Subtype.val) = moduli F J := by
  rw [moduli_down,mul_comm]
  refine prod_sdiff ?_
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact j.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma moduli_erase (F : ι → Type*) [∀ i, Field (F i)] (hj : i ∈ J) :
    (ringChar (F i):ℝ) * moduli F (J.erase i) = moduli F J := mul_prod_erase J (fun i => (ringChar (F i):ℝ)) hj
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

structure Measures (E : Finset α) (X : α → Space F) (N r W B : ℝ) : Prop where
  card : (E.card:ℝ) ≤ N
  full : Limited E X univ r N
  fix : ∀ i, Limited E X {i} W (N*B)
  proper : ∀ J : Finset ι, J ≠ univ → Limited E X J (moduli F J) (N*B)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def width (F : ι → Type*) [∀ i, Field (F i)] (r B : ℝ) (J : Finset ι) :=
  if J = univ then r else moduli F J / B

variable {B : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma width_pos (F : ι → Type*) [∀ i, Field (F i)] [∀ i, Fintype (F i)]
    (hr : 0 < r) (hB : 0 < B) (J : Finset ι) : 0 < width F r B J := by
  unfold width; split
  · exact hr
  · exact div_pos (moduli_pos F _) hB

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma width_mod (hr : r*B ≤ moduli F univ) (hB : 0 < B) (J : Finset ι) :
    width F r B J * B ≤ moduli F J := by
  by_cases he : J = univ
  · subst J; simpa [width] using hr
  · simp only [width,if_neg he,div_mul_cancel₀ _ hB.ne',le_rfl]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Measures.down (v : Measures E X N r W B) (hN : 0 < N)
    (hr : r*B ≤ moduli F univ) (hB : 0 < B) (h₁ : 1 ≤ A) (ha : B ≤ A) (J : Finset ι) :
    Bounds E (Classes.down X J) N (width F r B J) W A := by
  refine ⟨v.card,down_limited ?_,?_,?_⟩
  · rw [univ_down]
    by_cases he : J = univ
    · subst J; simpa [width] using v.full
    rw [width,if_neg he]
    intro D hD hd
    rw [← mul_div_assoc,div_le_iff₀ hB]
    exact v.proper J he _ hD hd
  · intro i
    apply down_limited
    rw [image_singleton]
    exact (v.fix _).weaken Subset.rfl le_rfl (mul_le_mul_of_nonneg_left ha hN.le)
  · intro i
    apply down_limited
    rw [erase_down]
    intro D hD hx
    have he : J.erase i.val ≠ univ := fun he => notMem_erase i.val J (he.symm ▸ mem_univ _)
    have hh := v.proper _ he D hD hx
    have hp := prime_pos (F i)
    have ht := width_mod hr hB J
    rw [← moduli_erase F i.2] at ht
    have hd : D.card * width F r B J ≤ N * (ringChar (F i):ℝ) := by
      apply le_of_mul_le_mul_right _ hB
      calc
        _ = (D.card:ℝ) * (width F r B J * B) := mul_assoc _ _ _
        _ ≤ D.card * ((ringChar (F i):ℝ) * moduli F (J.erase i.val)) :=
          mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)
        _ = D.card * moduli F (J.erase i.val) * (ringChar (F i):ℝ) := by ring
        _ ≤ N*B*(ringChar (F i):ℝ) := mul_le_mul_of_nonneg_right hh hp.le
        _ = _ := by ring
    exact hd.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hp.le h₁) hN.le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma moduli_ge {U : ℝ} (h : 1 ≤ U) (hp : ∀ i, U ≤ (ringChar (F i):ℝ))
    (hJ : J.Nonempty) : U ≤ moduli F J := by
  obtain ⟨i,hi⟩ := hJ
  rw [← moduli_erase F hi]
  exact (hp i).trans (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_prod₀ (fun j _ => h.trans (hp j))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma moduli_le {U : ℝ} (h : 1 ≤ U) (hp : ∀ i, (ringChar (F i):ℝ) ≤ U^2)
    (hJ : 2*J.card ≤ b) : moduli F J ≤ U^b := by
  calc
    _ ≤ ∏ _i ∈ J, U^2 := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hp i)
    _ = U^(2*J.card) := by rw [prod_const,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ h hJ
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

variable {B Q : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rank (E : Finset α) (X Y : α → Space F) (g : Moves F) (d : ℝ) (J : Finset ι) :=
  (fit E X Y g J).card * moduli F J / d^J.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rank_zero (E : Finset α) (X Y : α → Space F) (g : Moves F) (d : ℝ) :
    rank E X Y g d ∅ = (E.card:ℝ)^2 := by
  simp [rank,fit,moduli,sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rank_sub (hd : 1 ≤ d) (h : ∀ I, rank E X Y g d I ≤ rank E X Y g d J)
    (I : Finset J) (hi : I.Nonempty) :
    (compatible E (down X J) (down Y J) (pick g J) I).card ≤
      moduli (partF F J) I * (((compatible E (down X J) (down Y J) (pick g J) ∅).card:ℝ)/d) := by
  rw [fit_sublist,fit_down]
  let K := J \ I.image Subtype.val
  have he : K.card + I.card = J.card := by
    have ht : I.image Subtype.val ⊆ J := by
      intro i hi
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact i.2
    simpa [card_image_of_injective _ Subtype.val_injective] using card_sdiff_add_card_eq_card ht
  have hd' : 0 < d := by linarith
  have hh := h K
  rw [rank,rank,← moduli_remove F J I,← he,pow_add,
    div_le_div_iff₀ (by positivity) (by positivity)] at hh
  have hp := moduli_pos F K
  have ht : 0 < moduli F K*d^K.card := by positivity
  rw [← mul_div_assoc,le_div_iff₀ hd']
  refine le_trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ hd (card_pos.mpr hi).ne') (Nat.cast_nonneg _)) ?_
  apply le_of_mul_le_mul_right _ ht
  unfold K at *
  linarith only [hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rank_main (_hn : 0 < N) (hr : 0 < r) (hz : 0 < Z) (hd : 1 ≤ d)
    (h : ∀ I, rank E X Y g d I ≤ rank E X Y g d J)
    (hh : N^2/(r*Z) ≤ (fit E X Y g univ).card) :
    N^2 * moduli F univ ≤
      (fit E X Y g J).card * moduli F J * r * (Z*d^Fintype.card ι) := by
  have hd' : 0 < d := by linarith
  have he := h univ
  rw [rank,rank,card_univ] at he
  have hp := moduli_pos F J
  have ha := div_le_self (by positivity : 0 ≤ (fit E X Y g J).card * moduli F J)
    (one_le_pow₀ hd (n:=J.card))
  have hb := (div_le_iff₀ (by positivity)).mp (he.trans ha)
  have hc := (div_le_iff₀ (by positivity)).mp hh
  linarith only [mul_le_mul_of_nonneg_right hc (moduli_pos F univ).le,
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ r*Z)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem choose_projection (hE : (E.card:ℝ) ≤ N)
    (hn : 0 < N) (hr : 0 < r) (hz : 0 < Z) (hd : 1 ≤ d)
    (hb : Z*d^Fintype.card ι < B) (hb' : Z*d^Fintype.card ι ≤ Q)
    (hm : r*B ≤ moduli F univ) (hh : N^2/(r*Z) ≤ (fit E X Y g univ).card) :
    ∃ J : Finset ι, J.Nonempty ∧ pick g J ∈
      redSlice E (down X J) (down Y J) N (width F r B J) Q d := by
  obtain ⟨J,_,he⟩ := exists_max_image univ (rank E X Y g d) (univ_nonempty)
  have h := fun I => he I (mem_univ _)
  have hl := rank_main hn hr hz hd h hh
  have hd' : 0 < d := by linarith
  have h₀ : 0 < Z*d^Fintype.card ι := by positivity
  have hB := h₀.trans hb
  have hQ := h₀.trans_le hb'
  let f := ((fit E X Y g J).card:ℝ)
  have hq := moduli_pos F J
  have ha : N^2*B ≤ f * moduli F J * (Z*d^Fintype.card ι) := by
    apply le_of_mul_le_mul_right _ hr
    unfold f
    linarith only [hl,mul_le_mul_of_nonneg_left hm (sq_nonneg N)]
  refine ⟨J,?_,mem_filter.mpr ⟨mem_univ _,?_,rank_sub hd h⟩⟩
  · by_contra! hn'
    subst J
    simp [f,fit,moduli] at ha
    have hh' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hE 2) h₀.le
    nlinarith only [ha,hh',mul_lt_mul_of_pos_left hb (sq_pos_of_pos hn)]
  · rw [fit_down,div_le_iff₀ (mul_pos (width_pos F hr hB J) hQ)]
    have hf : 0 ≤ f := Nat.cast_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb' (width_pos F hr hB J).le) hf)
    unfold width
    by_cases hJ : J = univ
    · rw [if_pos hJ]
      apply le_of_mul_le_mul_right _ hq
      rw [← hJ] at hl
      linarith only [hl]
    · rw [if_neg hJ]
      unfold f at *
      field_simp
      linarith only [ha]
end Erdos89.Classes

end
end


/- PairLists -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

variable {B Q : ℝ}

structure Lists (E : Finset α) (N w : ℝ) (L : Finset (Finset (α × α))) : Prop where
  sub : ∀ D ∈ L, D ⊆ E ×ˢ E
  small : ∀ D ∈ L, (D.card:ℝ) ≤ N^2/w^80
  total : ∑ D ∈ L, (D.card:ℝ) ≤ N^2*w^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Covered (E : Finset α) (X Y : α → Space F) (N r Z w : ℝ) :=
  ∃ L, Lists E N w L ∧ ∀ g : Moves F, N^2/(r*Z) ≤ (fit E X Y g univ).card →
    ∃ D ∈ L, fit E X Y g univ ⊆ D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Lists.indexed {β : Type*} [DecidableEq β] (U : Finset β)
    (idx : β → Finset (α × α))
    (hs : ∀ u ∈ U, idx u ⊆ E ×ˢ E) (hb : ∀ u ∈ U, ((idx u).card:ℝ) ≤ N^2/w^80)
    (ht : ∑ u ∈ U, ((idx u).card:ℝ) ≤ N^2*w^2) : Lists E N w (U.image idx) := by
  constructor
  · intro D hD
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hD
    exact hs u hu
  · intro D hD
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hD
    exact hb u hu
  · exact (sum_image_le_of_nonneg (fun _ _ => Nat.cast_nonneg _)).trans ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma root100 (hw : 0 < w) : (w^100)^((1:ℝ)/100) = w := by
  rw [← rpow_natCast_mul hw.le]
  norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma fit_all (E : Finset α) (X Y : α → Space F) (g : Moves F) :
    fit E X Y g univ = compatible E X Y g ∅ := by
  ext p
  simp only [fit,mem_filter,compatible_empty,funext_iff,act_coord,mem_univ,forall_true_left]

structure Family (E : Finset α) (X Y : α → Space F)
    (N r Z B Q d w A : ℝ) (b : ℕ) : Prop where
  n : 0 < N
  pos : 0 < r
  test : 0 < Z
  high : 1 ≤ B
  price : 10 ≤ A
  large : B ≤ A
  wpos : 1 ≤ w
  dim : 2*Fintype.card ι ≤ b
  cheap : B ≤ w
  list : (2:ℝ)^Fintype.card ι ≤ w
  loss : Z*d^Fintype.card ι < B
  threshold : Z*d^Fintype.card ι ≤ Q
  fee : Q ≤ A
  start : 2*(5:ℝ)^Fintype.card ι ≤ d
  slack : d ≤ A
  small : w^100 ≤ r*B
  big : r*B ≤ moduli F univ
  primes : ∀ i, w^100 ≤ (ringChar (F i):ℝ)
  distinct : Function.Injective fun i => ringChar (F i)
  top : r ≤ (w^100)^b
  interval : Fintype.card ι ≥ 2 → ∀ i, (ringChar (F i):ℝ) ≤ (w^100)^2
  ready : Adequate b A (w^100)
  src : Measures E X N r (w^100) B
  tgt : Measures E Y N r (w^100) B
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

variable {B Q : ℝ}

namespace Family
variable (h : Family E X Y N r Z B Q d w A b)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Bpos : 0 < B := zero_lt_one.trans_le h.high
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma width_scale : 0 < w := zero_lt_one.trans_le h.wpos
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma base : 1 ≤ w^100 := one_le_pow₀ h.wpos
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma dpos : 1 ≤ d := by
  linarith [h.start,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n:=Fintype.card ι)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma width_top (hJ : J.Nonempty) : width F r B J ≤ (w^100)^b := by
  by_cases he : J = univ
  · subst J; simpa [width] using h.top
  rw [width,if_neg he]
  have hi : J ⊂ univ := ssubset_univ_iff.mpr he
  have hj := card_lt_card hi
  rw [card_univ] at hj
  exact (div_le_self (moduli_pos F _).le h.high).trans (moduli_le h.base
    (h.interval (by have := card_pos.mpr hJ; omega)) (by have := h.dim; omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma width_bot (hJ : J.Nonempty) : w^80 ≤ width F r B J := by
  have he : w^100 ≤ width F r B J * B := by
    unfold width
    split
    · exact h.small
    · rw [div_mul_cancel₀ _ h.Bpos.ne']
      exact moduli_ge h.base h.primes hJ
  apply le_of_mul_le_mul_right _ h.Bpos
  refine le_trans ?_ he
  exact (mul_le_mul_of_nonneg_left h.cheap (by have := h.width_scale; positivity)).trans
    (by rw [← pow_succ]; exact pow_le_pow_right₀ h.wpos (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma section_count (hJ : J.Nonempty) :
    ((redSlice E (down X J) (down Y J) N (width F r B J) Q d).card:ℝ) ≤
      width F r B J * w := by
  have hm : Fintype.card J ≤ Fintype.card ι := by rw [Fintype.card_coe]; exact card_le_univ _
  have hr := width_pos F h.pos h.Bpos J
  have hu := h.ready (Fintype.card J) (by have := h.dim; omega) _ hr (h.width_top hJ)
  have hd : 2*(5:ℝ)^Fintype.card J ≤ d := le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm) (by norm_num)) h.start
  have he : Function.Injective (fun i => ringChar (partF F J i)) :=
    fun _ _ hv => Subtype.ext (h.distinct hv)
  have hg := redSlice_count (F:=partF F J) h.n hr (zero_lt_one.trans_le h.base) h.price
    (lt_of_lt_of_le (by have := h.test; have := h.dpos; positivity) h.threshold)
    h.fee hu (fun i => h.primes i) he hd h.slack
    (h.src.down h.n h.big h.Bpos (by linarith [h.price]) h.large J)
    (h.tgt.down h.n h.big h.Bpos (by linarith [h.price]) h.large J)
  rwa [root100 h.width_scale] at hg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma comp_bound (J : Finset ι) (g : Moves (partF F J)) :
    ((compatible E (down X J) (down Y J) g ∅).card:ℝ) ≤ N^2 / width F r B J :=
  compatible_bound h.src.card h.n (width_pos F h.pos h.Bpos J)
    (h.tgt.down h.n h.big h.Bpos (by linarith [h.price]) h.large J).full _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma section_sum (hJ : J.Nonempty) :
    ∑ g ∈ redSlice E (down X J) (down Y J) N (width F r B J) Q d,
      ((compatible E (down X J) (down Y J) g ∅).card:ℝ) ≤ N^2*w := by
  have hr := width_pos F h.pos h.Bpos J
  refine (sum_le_card_nsmul _ _ _ (fun g _ => h.comp_bound J g)).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (h.section_count hJ) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end Family
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

variable {B Q : ℝ}

namespace Family
variable (h : Family E X Y N r Z B Q d w A b)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cover : Covered E X Y N r Z w := by
  let I := (univ : Finset (Finset ι)).filter Finset.Nonempty
  let R := fun J => redSlice E (down X J) (down Y J) N (width F r B J) Q d
  let D := I.sigma R
  let idx := fun p : (J : Finset ι) × Moves (partF F J) =>
    compatible E (down X p.1) (down Y p.1) p.2 ∅
  refine ⟨D.image idx,Lists.indexed _ _ (fun _ _ => filter_subset _ _) ?_ ?_,?_⟩
  · rintro ⟨J,g⟩ hg
    have hJ : J.Nonempty := (mem_filter.mp (mem_sigma.mp hg).1).2
    exact (h.comp_bound J g).trans (div_le_div_of_nonneg_left
      (sq_nonneg _) (by have := h.width_scale; positivity) (h.width_bot hJ))
  · have hi : (I.card:ℝ) ≤ w := by
      refine le_trans (Nat.cast_le.mpr (card_le_univ _)) ?_
      simpa only [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat] using h.list
    unfold D
    rw [sum_sigma]
    have hh (J) (hJ : J ∈ I) := h.section_sum (J:=J) (mem_filter.mp hJ).2
    refine (sum_le_card_nsmul _ _ _ hh).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hi (by have := h.width_scale; positivity)).trans
      (by apply le_of_eq; ring)
  · intro g hg
    obtain ⟨J,hJ,hg'⟩ := choose_projection h.src.card h.n h.pos h.test
      h.dpos h.loss h.threshold h.big hg
    refine ⟨_,mem_image.mpr ⟨⟨J,pick g J⟩,mem_sigma.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hJ⟩,hg'⟩,rfl⟩,?_⟩
    change fit _ _ _ _ _ ⊆ compatible _ _ _ _ _
    rw [fit_down]
    exact fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,fun i _ =>
      (mem_filter.mp hp).2 _ (mem_univ i)⟩

end Family
end Erdos89.Classes

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Classes
open Symmetry

variable {α : Type*} [DecidableEq α] {E D : Finset α}
    {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, Field (F i)] [∀ i, DecidableEq (F i)] [∀ i, Fintype (F i)]
    {X Y : α → Space F} {g : Moves F} {J I : Finset ι} {i : ι}
    {N r w A d Z W : ℝ} {b : ℕ}

variable {B Q : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def RestrictedCover (E : Finset α) (X Y : α → Space F) (N r Z w : ℝ)
    (Good : Moves F → Prop) :=
  ∃ L, Lists E N w L ∧ ∀ g : Moves F, Good g →
    N^2/(r*Z) ≤ (fit E X Y g univ).card → ∃ D ∈ L, fit E X Y g univ ⊆ D

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Covered.restrict (h : Covered E X Y N r Z w) (Good : Moves F → Prop) :
    RestrictedCover E X Y N r Z w Good := by
  obtain ⟨D,hD,he⟩ := h
  exact ⟨D,hD,fun _ _ => he _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma twin_cover {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {X Y : α → Space (Twin K)} (hn : 0 < N) (hr : 0 < r) (hw : 1 ≤ w)
    (ha : 10 ≤ A) (hz : 0 < Z) (hz' : Z ≤ A) (hu : Ready 2 A (w^100) r)
    (hp : w^100 ≤ (ringChar K:ℝ)) (hm : w^80 ≤ r) (ht : r ≤ ringChar K*A)
    (hx : Bounds E X N r (w^100) A) (hy : Bounds E Y N r (w^100) A)
    (hf : ∀ i : Bool, Limited E X (univ.erase i) r (N*A)) :
    RestrictedCover E X Y N r Z w Reciprocal := by
  let R := (univ : Finset (Moves (Twin K))).filter fun g =>
    N^2/(r*Z) ≤ (fit E X Y g univ).card ∧ Reciprocal g
  let idx := fun g => compatible E X Y g ∅
  have hw' : 0 < w := by linarith
  have hR : (R.card:ℝ) ≤ r*w := by
    rw [← root100 hw']
    refine reciprocal_count hu ha hp ht (hx.caps hn hr (by positivity) (by linarith))
      (hy.caps hn hr (by positivity) (by linarith)) (fun i => density_slice hn hr (hf i)) ?_
    intro g hg
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hg).2
    rw [fit_all] at h₁
    refine ⟨?_,h₂⟩
    rw [corr_value]
    calc
      _ ≤ r/Z := div_le_div_of_nonneg_left hr.le hz hz'
      _ = (r/N)^2 * (N^2/(r*Z)) := by field_simp
      _ ≤ _ := by gcongr
  have hh (g) : ((idx g).card:ℝ) ≤ N^2/r := compatible_bound hx.card hn hr hy.full _ _
  refine ⟨R.image idx,Lists.indexed _ _ (fun _ _ => filter_subset _ _)
    (fun g _ => (hh g).trans (div_le_div_of_nonneg_left
      (sq_nonneg _) (by positivity) hm)) ?_,?_⟩
  · refine (sum_le_card_nsmul R _ _ (fun g _ => hh g)).trans ?_
    rw [nsmul_eq_mul]
    calc
      _ ≤ (r*w)*(N^2/r) := by gcongr
      _ = N^2*w := by field_simp
      _ ≤ N^2*w^2 := by gcongr; nlinarith
  · intro g he hg
    exact ⟨idx g,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hg,he⟩),
      le_of_eq (fit_all _ _ _ _)⟩
end Erdos89.Classes

end
end


/- ListCharge -/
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def hit (o : Bool) (A B : Finset ℂ) (g : Motion) :=
  A.filter fun x => send o g x ∈ B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def num (o : Bool) (A B : Finset ℂ) (g : Motion) : ℝ := (hit o A B g).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma num_self (o : Bool) (A : Finset ℂ) (g : Motion) :
    num o A A g = Spatial.mass o A g := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma num_nn (o : Bool) (A B : Finset ℂ) (g : Motion) : 0 ≤ num o A B g := Nat.cast_nonneg _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma num_mono (ha : A ⊆ D) (hb : B ⊆ E) (o : Bool) (g : Motion) :
    num o A B g ≤ num o D E g :=
  Nat.cast_le.mpr (card_le_card fun _ h => mem_filter.mpr
    ⟨ha (mem_filter.mp h).1,hb (mem_filter.mp h).2⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma num_pop (o : Bool) (A B : Finset ℂ) (g : Motion) :
    num o A B g = pop (A.image (twist o) ×ˢ B) g := by
  apply congrArg Nat.cast
  refine card_bij (fun x _ => (twist o x,send o g x)) ?_ ?_ ?_
  · intro x hx
    exact mem_matchesOf.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩,rfl⟩
  · exact fun _ _ _ _ he => (twist_iso o).injective (Prod.mk.inj he).1
  · rintro ⟨a,b⟩ hab
    obtain ⟨h,h'⟩ := mem_matchesOf.mp hab
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨x,hx,ha⟩ := mem_image.mp ha
    change twist o x = a at ha
    change g.act a = b at h'
    subst a b
    exact ⟨x,mem_filter.mpr ⟨hx,hb⟩,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def back (o : Bool) (g : Motion) : Motion :=
  ⟨twist o g.u⁻¹,twist o (-g.u⁻¹*g.v)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma back_unit (o : Bool) (hg : ‖g.u‖ = 1) : ‖(back o g).u‖ = 1 := by
  simp [back,hg]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma back_send (o : Bool) (g : Motion) (x : ℂ) :
    send o (back o g) x = Spatial.inverse o g x := by
  cases o <;> simp [back,Spatial.inverse,send,twist,act] <;> ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma back_left (o : Bool) (hg : ‖g.u‖ = 1) (x : ℂ) : send o (back o g) (send o g x) = x := by
  rw [back_send,Spatial.undo o hg]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma back_right (o : Bool) (hg : ‖g.u‖ = 1) (x : ℂ) : send o g (send o (back o g) x) = x := by
  have he : g.u ≠ 0 := norm_ne_zero_iff.mp (by rw [hg]; norm_num)
  rw [back_send]
  simp [Spatial.inverse,send,act,he]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma back_inj (o : Bool) (hu : ∀ g ∈ G, ‖g.u‖ = 1) : Set.InjOn (back o) ↑G := by
  intro g hg h hh he
  have he' (x) : send o h x = send o g x := by
    have h₁ := back_left o (hu g hg) x
    rw [he] at h₁
    exact (congrArg (send o h) h₁.symm).trans (back_right _ (hu h hh) _)
  have hv := he' 0
  have hw := he' 1
  have hs : twist o 0 = 0 ∧ twist o 1 = 1 := by cases o <;> simp [twist]
  simp [send,act,hs] at hv hw
  have he₁ : g.u = h.u := by linear_combination hv - hw
  cases g; cases h; congr; exact hv.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma back_num (o : Bool) (A B : Finset ℂ) (hg : ‖g.u‖ = 1) :
    num o A B (back o g) = num o B A g := by
  apply congrArg Nat.cast
  apply card_bij' (fun x _ => send o (back o g) x) (fun x _ => send o g x)
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [back_right _ hg]; exact (mem_filter.mp hx).1⟩
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,by rw [back_left _ hg]; exact (mem_filter.mp hx).1⟩
  · exact fun _ _ => back_right _ hg _
  · exact fun _ _ => back_left _ hg _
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

structure Board (P U : Finset ℂ) (C Z w H : ℝ) (o : Bool) (G : Finset Motion) : Prop where
  sparse : SparseCount C
  one : 1 ≤ C
  base : 1024 ≤ Z
  far : Z^1024 ≤ w
  room : w^80 ≤ (P.card:ℝ)
  start : w^40 ≤ H
  sub : U ⊆ P
  unit : ∀ g ∈ G, ‖g.u‖ = 1
  lo : ∀ g ∈ G, H ≤ num o U U g
  hi : ∀ g ∈ G, num o U U g ≤ P.card / w^40

namespace Board
variable (v : Board P U C Z w H o G)
include v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma cp : 0 < C := zero_lt_one.trans_le v.one
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma zp : 0 < Z := by linarith [v.base]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma z1 : 1 ≤ Z := by linarith [v.base]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma zw : Z ≤ w := (le_self_pow₀ v.z1 (by decide)).trans v.far
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma wp : 0 < w := v.zp.trans_le v.zw
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma w1 : 1 ≤ w := v.z1.trans v.zw
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma n1 : 1 ≤ (P.card:ℝ) := (one_le_pow₀ v.w1).trans v.room
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma np : 0 < (P.card:ℝ) := zero_lt_one.trans_le v.n1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma lpos : 0 < L P.card := lt_of_lt_of_le (by norm_num) (log_scale v.n1)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma hp : 0 < H := (pow_pos v.wp _).trans_le v.start
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma scale_pos : 0 < Local.scale P C := by
  have := v.cp; have := v.lpos; have := v.np
  unfold Local.scale; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma zpow {k : ℕ} (h : k ≤ 1024) : Z^k ≤ w := (pow_le_pow_right₀ v.z1 h).trans v.far

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma reverse : Board P U C Z w H o (G.image (back o)) := by
  refine ⟨v.sparse,v.one,v.base,v.far,v.room,v.start,v.sub,?_,?_,?_⟩
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    exact back_unit _ (v.unit _ hu)
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    rw [back_num _ _ _ (v.unit _ hu)]
    exact v.lo _ hu
  · intro g hg
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    rw [back_num _ _ _ (v.unit _ hu)]
    exact v.hi _ hu

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma subset {F : Finset Motion} (h : F ⊆ G) : Board P U C Z w H o F :=
  ⟨v.sparse,v.one,v.base,v.far,v.room,v.start,v.sub,fun _ hg => v.unit _ (h hg),
    fun _ hg => v.lo _ (h hg),fun _ hg => v.hi _ (h hg)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pool_log : L (pool o P).card ≤ 2*L P.card := by
  have hh : (P.card:ℝ) ≤ (pool o P).card := Nat.cast_le.mpr (card_le_card subset_union_left)
  have hl := v.n1
  have he : ((pool o P).card:ℝ) ≤ 2*P.card := by exact_mod_cast pool_size o P
  unfold L
  rw [two_mul (log _),← log_mul (by positivity) (by positivity)]
  exact log_le_log (by linarith) (by nlinarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma band_log : 1 + log (P.card/w^40) - log (w^40) ≤ 4*L P.card := by
  have hn := v.np
  have hw := v.wp
  have hw' := one_le_pow₀ v.w1 (n:=40)
  have hh : P.card/w^40 ≤ 2*(P.card:ℝ) :=
    (div_le_self hn.le hw').trans (by linarith)
  have ht := log_le_log (by positivity) hh
  change log _ ≤ L P.card at ht
  linarith [log_nonneg hw',log_scale v.n1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma band_ok : 2 ≤ w^40 ∧ w^40 ≤ P.card / w^40 := by
  have hw := v.wp
  exact ⟨(show 2 ≤ w by linarith [v.base,v.zw]).trans (le_self_pow₀ v.w1 (by decide)),
    (le_div_iff₀ (by positivity)).mpr (by rw [← pow_add]; exact v.room)⟩

end Board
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

namespace Board
variable (v : Board P U C Z w H o G)
include v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma incidence {J : Finset Segment} (hJ : J ⊆ pool o P ×ˢ pool o P)
    (hm : 0 < M) (hm' : M ≤ w^40) (hj : (J.card:ℝ) ≤ (P.card/M)^2)
    (hg : ∀ g ∈ G, w^40 ≤ pop J g ∧ pop J g ≤ P.card/w^40) :
    ∑ g ∈ G, pop J g ^ 2 ≤ (128 * C * L P.card * (P.card/M)) * J.card := by
  obtain ⟨hw,hk⟩ := v.band_ok
  have hb := (v.sparse.band v.cp.le hJ v.unit hw hk hg).1
  have hc := v.cp
  have hn := v.np
  have hp := v.wp
  have hl := v.lpos
  have h₁ : P.card/w^40 ≤ P.card/M := div_le_div_of_nonneg_left hn.le hm hm'
  have h₂ : (pool o P).card/w^40 ≤ 2*(P.card/M) := by
    rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by exact_mod_cast pool_size o P) hm hm'
  have h₃ : √(J.card:ℝ) ≤ P.card/M := sqrt_le_iff.mpr ⟨by positivity,hj⟩
  have h₄ : P.card/w^40 + (pool o P).card/w^40 + √(J.card:ℝ) ≤ 4*(P.card/M) := by
    linarith
  apply hb.trans
  calc
    _ ≤ 8*(C*(P.card/w^40 + (pool o P).card/w^40 + √(J.card:ℝ))*J.card) *
        (4*L P.card) := mul_le_mul_of_nonneg_left v.band_log (by positivity)
    _ ≤ 8*(C*(4*(P.card/M))*J.card)*(4*L P.card) := by gcongr
    _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma energy : ∑ g ∈ G, num o U U g ^ 2 ≤ 128*Local.scale P C := by
  let J := U.image (twist o) ×ˢ U
  have hJ : J ⊆ pool o P ×ˢ pool o P :=
    product_subset_product (Spatial.pool_sub _ v.sub) (v.sub.trans subset_union_left)
  have hh : (J.card:ℝ) ≤ (P.card:ℝ)^2 := by
    unfold J
    rw [card_product,card_image_of_injective _ (twist_iso o).injective,Nat.cast_mul,sq]
    have he : (U.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card v.sub)
    gcongr
  have hb := v.incidence hJ (by norm_num : (0:ℝ) < 1) (one_le_pow₀ v.w1)
    (by rwa [div_one]) (fun g hg => by
      unfold J
      rw [← num_pop]
      exact ⟨v.start.trans (v.lo _ hg),v.hi _ hg⟩)
  simp_rw [num_pop]
  apply hb.trans
  have hc := v.cp; have hl := v.lpos
  rw [div_one]
  exact le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
    (le_of_eq (by unfold Local.scale; ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma local_energy (hE : E ⊆ U) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ 128*Local.scale P C :=
  le_trans (sum_le_sum (fun g _ => pow_le_pow_left₀ (num_nn ..) (num_mono hE hE o g) _)) v.energy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma singletons : (∑ g ∈ G, num o U U g) * H ≤ 128*Local.scale P C := by
  rw [sum_mul]
  refine le_trans (sum_le_sum ?_) v.energy
  exact fun g hg => by rw [sq]; exact mul_le_mul_of_nonneg_left (v.lo g hg) (num_nn ..)

end Board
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
def Captures (o : Bool) (E : Finset ℂ) (J : Finset Segment) (g : Motion) :=
  ∀ x ∈ hit o E E g, (x,send o g x) ∈ J

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma num_eq_lines {J : Finset Segment} (hJ : J ⊆ E ×ˢ E)
    (hg : Captures o E J g) :
    pop (J.image (Spatial.flipX o)) g = num o E E g :=
  Spatial.cluster_pop hJ hg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Board.one_list (v : Board P U C Z w H o G) (he : E ⊆ U)
    {J : Finset Segment} (hJ : J ⊆ E ×ˢ E) (hj : (J.card:ℝ) ≤ (P.card:ℝ)^2/w^80)
    (hg : ∀ g ∈ G, Captures o E J g ∧ w^40 ≤ num o E E g) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ (128*C*L P.card*(P.card/w^40))*J.card := by
  let D := J.image (Spatial.flipX o)
  have hd : D ⊆ pool o P ×ˢ pool o P := Spatial.cluster_sub o
    (hJ.trans (product_subset_product (he.trans v.sub) (he.trans v.sub)))
  have hc : D.card = J.card := card_image_of_injective _ (Spatial.flip_inj _)
  have hh (g) (h : g ∈ G) : pop D g = num o E E g := num_eq_lines hJ (hg g h).1
  rw [← hc,← sum_congr rfl (f:=fun g => pop D g ^ 2) (fun g h => congrArg (· ^ 2) (hh g h))]
  refine v.incidence hd (pow_pos v.wp _) le_rfl ?_ ?_
  · rw [hc,div_pow,← pow_mul]
    exact hj
  · intro g h
    rw [hh _ h]
    exact ⟨(hg _ h).2,(num_mono he he _ _).trans (v.hi _ h)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sum_cover {α β : Type*} {A : Finset α} {I : Finset β} (q : α → β → Prop)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (h : ∀ a ∈ A, ∃ i ∈ I, q a i) :
    ∑ a ∈ A, p a ≤ ∑ i ∈ I, ∑ a ∈ A.filter (fun a => q a i), p a := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨i,hi,he⟩ := h _ ha
  refine le_trans (le_of_eq (if_pos he).symm) (single_le_sum (f:=fun x => if q a x then p a else 0) ?_ hi)
  exact fun _ _ => by split <;> simp [hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Board.lists (v : Board P U C Z w H o G) (he : E ⊆ U)
    (hL : Lists E P.card w L₀) (hg : ∀ g ∈ G, ∃ J ∈ L₀, Captures o E J g)
    (hm : ∀ g ∈ G, w^40 ≤ num o E E g) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ 128*Local.scale P C/w^38 := by
  refine le_trans (sum_cover (fun g J => Captures o E J g) (fun _ => sq_nonneg _) hg) ?_
  have hh (J) (hj : J ∈ L₀) := (v.subset (filter_subset (Captures o E J) _)).one_list he
    (hL.sub _ hj) (hL.small _ hj) (fun g h => ⟨(mem_filter.mp h).2,hm _ (mem_filter.mp h).1⟩)
  refine (sum_le_sum hh).trans ?_
  rw [← mul_sum]
  have hl := v.lpos; have hc := v.cp; have hw := v.wp
  refine (mul_le_mul_of_nonneg_left hL.total (by positivity)).trans ?_
  unfold Local.scale
  exact le_of_eq (by field_simp)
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

namespace Board
variable (v : Board P U C Z w H o G)
include v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma light {p : Motion → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ g ∈ G, p g ≤ b * num o U U g) :
    ∑ g ∈ G, p g ≤ b * (128*Local.scale P C/H) := by
  refine (sum_le_sum hp).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ v.hp).mpr v.singletons) hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma all_lists (he : E ⊆ U) (hH : w^50 ≤ H)
    (hL : Lists E P.card w L₀) (hg : ∀ g ∈ G, ∃ J ∈ L₀, Captures o E J g) :
    ∑ g ∈ G, num o E E g ^ 2 ≤ 256*Local.scale P C/w^10 := by
  let q := fun g => w^40 ≤ num o E E g
  have hh := (v.subset (filter_subset q G)).lists he hL
    (fun _ h => hg _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hw := v.wp
  have hb : ∑ g ∈ G.filter (fun g => ¬q g), num o E E g ^ 2 ≤
      w^40 * (128*Local.scale P C/H) := by
    apply (v.subset (filter_subset _ _)).light (by positivity)
    intro g h
    rw [sq]
    exact mul_le_mul (le_of_not_ge (mem_filter.mp h).2) (num_mono he he o g)
      (num_nn ..) (by positivity)
  rw [← sum_filter_add_sum_filter_not G q]
  refine (add_le_add hh hb).trans ?_
  have hs := v.scale_pos
  calc
    _ ≤ 128*Local.scale P C/w^10 + w^40*(128*Local.scale P C/w^50) := by
      gcongr
      · exact v.w1
      · decide
    _ = _ := by field_simp; ring

omit v in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma weight_cs {a b : Motion → ℝ} {u t : ℝ} (ha : ∑ g ∈ G, a g^2 ≤ u)
    (hb : ∑ g ∈ G, b g^2 ≤ t)  :
    (∑ g ∈ G, a g*b g)^2 ≤ u*t :=
  (sum_mul_sq_le_sq_mul_sq G a b).trans (mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _)
    ((sum_nonneg fun _ _ => sq_nonneg _).trans ha))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma relative_cs {a b : Motion → ℝ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : ∑ g ∈ G, a g^2 ≤ 256*Local.scale P C*x^2)
    (hb : ∑ g ∈ G, b g^2 ≤ 256*Local.scale P C*y^2) :
    ∑ g ∈ G, a g*b g ≤ 256*Local.scale P C*x*y := by
  have hs := v.scale_pos
  have hh := weight_cs ha hb
  apply le_of_sq_le_sq _ (by positivity)
  exact hh.trans (le_of_eq (by ring))

end Board
end Erdos89.Classes

end
end


/- ForcedEnergy -/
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rep (o : Bool) (A B : Finset ℂ) (g : Motion) : ℝ :=
  if 2 ≤ num o A B g then num o A B g else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rep_nn (o : Bool) (A B : Finset ℂ) (g : Motion) : 0 ≤ rep o A B g := by
  unfold rep; split
  · exact num_nn ..
  · exact le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rep_le (o : Bool) (A B : Finset ℂ) (g : Motion) : rep o A B g ≤ num o A B g := by
  unfold rep; split
  · exact le_rfl
  · exact num_nn ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma num_le_rep (o : Bool) (A B : Finset ℂ) (g : Motion) :
    num o A B g ≤ rep o A B g + 2 := by
  unfold rep; split <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def due (o : Bool) (A B : Finset ℂ) (g : Motion) :=
  charge (A.image (twist o)) B g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma due_nn (o : Bool) (A B : Finset ℂ) (g : Motion) : 0 ≤ due o A B g := charge_nonneg ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma due_eq (o : Bool) (A B : Finset ℂ) (g : Motion) :
    rep o A B g ^ 2 = due o A B g * √((A.card:ℝ)*B.card) := by
  rw [due,charge,← num_pop,card_image_of_injective _ (twist_iso _).injective,rep]
  split_ifs with h
  · have ha : A.Nonempty := by
      by_contra! ha
      norm_num [ha,num,hit] at h
    have hb : B.Nonempty := by
      by_contra! hb
      norm_num [hb,num,hit] at h
    have ha' := card_pos.mpr ha
    have hb' := card_pos.mpr hb
    exact (div_mul_cancel₀ _ (by positivity)).symm
  · simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Board.due_total (v : Board P U C Z w H o G) (ha : A ⊆ U) (hb : B ⊆ U) :
    ∑ g ∈ G, due o A B g ≤ 64*C*L P.card*(A.card*B.card) := by
  have hh := v.sparse.charge_le v.cp.le (Spatial.pool_sub o (ha.trans v.sub))
    ((hb.trans v.sub).trans subset_union_left) v.unit
  rw [card_image_of_injective _ (twist_iso o).injective] at hh
  have hc := v.cp
  refine hh.trans ?_
  calc
    _ ≤ 32*C*(2*L P.card)*((A.card:ℝ)*B.card) := by gcongr; exact v.pool_log
    _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Board.rep_total (v : Board P U C Z w H o G) (ha : A ⊆ U) (hb : B ⊆ U) :
    ∑ g ∈ G, rep o A B g ^ 2 ≤
      64*C*L P.card*(A.card*B.card)*√((A.card:ℝ)*B.card) := by
  simp_rw [due_eq,← sum_mul]
  exact mul_le_mul_of_nonneg_right (v.due_total ha hb) (sqrt_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Board.rep_energy (v : Board P U C Z w H o G) (he : E ⊆ U) :
    ∑ g ∈ G, rep o E E g ^ 2 ≤ 128*Local.scale P C :=
  (sum_le_sum fun _ _ => pow_le_pow_left₀ (rep_nn ..) (rep_le ..) _).trans (v.local_energy he)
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

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bin (A : Finset ℂ) (X : ℂ → α) (a : α) := A.filter fun x => X x = a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Forced (o : Bool) (A B : Finset ℂ) (g : Motion) (Y : ℂ → β) :=
  ∃ b, ∀ x ∈ hit o A B g, Y (send o g x) = b
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def FixedInput (o : Bool) (E : Finset ℂ) (g : Motion) (X : ℂ → α) :=
  ∃ a, ∀ x ∈ hit o E E g, X x = a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bin_sub (A : Finset ℂ) (X : ℂ → α) (a : α) : bin A X a ⊆ A := filter_subset _ _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mem_bin : x ∈ bin A X a ↔ x ∈ A ∧ X x = a := mem_filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bin_sum (A : Finset ℂ) (X : ℂ → α) :
    ∑ a ∈ A.image X, ((bin A X a).card:ℝ) = A.card := by
  exact freq_sum (fun x h => mem_image_of_mem X h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rep_restrict (hA : D ⊆ A) (hB : E ⊆ B)
    (hh : ∀ x ∈ hit o A B g, x ∈ D ∧ send o g x ∈ E) :
    rep o A B g = rep o D E g := by
  have he : hit o A B g = hit o D E g := by
    apply Subset.antisymm
    · exact fun _ h => mem_filter.mpr (hh _ h)
    · exact fun _ h => mem_filter.mpr ⟨hA (mem_filter.mp h).1,hB (mem_filter.mp h).2⟩
  simp only [rep,num,he]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Forced.rep_sum (h : Forced o A B g Y) :
    rep o A B g ^ 2 ≤ ∑ b ∈ B.image Y, rep o A (bin B Y b) g ^ 2 := by
  by_cases he : (hit o A B g).Nonempty
  · obtain ⟨b,hb⟩ := h
    obtain ⟨x,hx⟩ := he
    have hm : b ∈ B.image Y := mem_image.mpr ⟨_,(mem_filter.mp hx).2,hb _ hx⟩
    rw [rep_restrict (D:=A) Subset.rfl (bin_sub B Y b) (fun y hy =>
      ⟨(mem_filter.mp hy).1,mem_bin.mpr ⟨(mem_filter.mp hy).2,hb y hy⟩⟩)]
    exact single_le_sum (f:=fun b => rep o A (bin B Y b) g ^ 2) (fun _ _ => sq_nonneg _) hm
  · have hn : rep o A B g = 0 := by simp [rep,num,not_nonempty_iff_eq_empty.mp he]
    rw [hn,zero_pow (by decide)]
    exact sum_nonneg fun _ _ => sq_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma forced_both (hx : FixedInput o E g X) (hy : Forced o E E g Y) :
    rep o E E g ^ 2 ≤
      ∑ a ∈ E.image X, ∑ b ∈ E.image Y, rep o (bin E X a) (bin E Y b) g ^ 2 := by
  by_cases he : (hit o E E g).Nonempty
  · obtain ⟨a,ha⟩ := hx
    obtain ⟨x,hx⟩ := he
    have hm : a ∈ E.image X := mem_image.mpr ⟨_,(mem_filter.mp hx).1,ha _ hx⟩
    rw [rep_restrict (bin_sub E X a) (E:=E) Subset.rfl (fun y h =>
      ⟨mem_bin.mpr ⟨(mem_filter.mp h).1,ha y h⟩,(mem_filter.mp h).2⟩)]
    have hf : Forced o (bin E X a) E g Y := by
      obtain ⟨b,hb⟩ := hy
      exact ⟨b,fun _ h => hb _ (mem_filter.mpr ⟨(mem_bin.mp (mem_filter.mp h).1).1,
        (mem_filter.mp h).2⟩)⟩
    refine le_trans hf.rep_sum (single_le_sum (f:=fun a => ∑ b ∈ E.image Y, rep o (bin E X a) (bin E Y b) g ^ 2) (fun _ _ => sum_nonneg
      (fun _ _ => sq_nonneg _)) hm)
  · have hn : rep o E E g = 0 := by simp [rep,num,not_nonempty_iff_eq_empty.mp he]
    rw [hn,zero_pow (by decide)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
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

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
    {X : ℂ → α} {Y : ℂ → β} {x y : ℂ} {a : α} {b : β}

namespace Board
variable (v : Board P U C Z w H o G)
include v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma size (h : E ⊆ U) : (E.card:ℝ) ≤ P.card :=
  Nat.cast_le.mpr (card_le_card (h.trans v.sub))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma one_target (ha : A ⊆ U) (he : E ⊆ U) (hg : ∀ g ∈ G, Forced o A E g Y)
    (_hm : 0 ≤ M)
    (hs : ∑ b ∈ E.image Y, (bin E Y b).card * √((A.card:ℝ)*(bin E Y b).card) ≤ P.card*M) :
    ∑ g ∈ G, rep o A E g ^ 2 ≤ 64*C*L P.card*A.card*P.card*M := by
  have hc := v.cp; have hl := v.lpos
  refine le_trans (sum_le_sum (fun g h => (hg _ h).rep_sum)) ?_
  rw [sum_comm]
  refine (sum_le_sum (fun b _ => v.rep_total ha ((bin_sub E Y b).trans he))).trans ?_
  have hh := mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 64*C*L P.card*(A.card:ℝ))
  rw [mul_sum] at hh
  rw [mul_assoc _ (P.card:ℝ) M]
  refine le_trans ?_ hh
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma forced_simple (ha : A ⊆ U) (he : E ⊆ U) (hg : ∀ g ∈ G, Forced o A E g Y)
    (_hm : 0 ≤ M) (hs : ∀ b, ((bin E Y b).card:ℝ) ≤ M) :
    ∑ g ∈ G, rep o A E g ^ 2 ≤ 64*C*L P.card*A.card*P.card*√(A.card*M) := by
  refine v.one_target ha he hg (sqrt_nonneg _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (v.size he) (sqrt_nonneg _))
  rw [← bin_sum E Y,sum_mul]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hs _) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma two_forced (he : E ⊆ U) (hg : ∀ g ∈ G, FixedInput o E g X ∧ Forced o E E g Y)
    (hm : 0 ≤ M)
    (hx : ∀ a, ((bin E X a).card:ℝ) ≤ M) (hy : ∀ b, ((bin E Y b).card:ℝ) ≤ M) :
    ∑ g ∈ G, rep o E E g ^ 2 ≤ 64*C*L P.card*(P.card:ℝ)^2*M := by
  have hc := v.cp; have hl := v.lpos
  refine le_trans (sum_le_sum (fun g h => forced_both (hg _ h).1 (hg _ h).2)) ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ a ∈ E.image X, ∑ b ∈ E.image Y,
        64*C*L P.card*((bin E X a).card*(bin E Y b).card)*M := by
      refine sum_le_sum fun a _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      refine (v.rep_total ((bin_sub _ _ _).trans he) ((bin_sub _ _ _).trans he)).trans
        (mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨hm,?_⟩) (by positivity))
      rw [sq]
      exact mul_le_mul (hx _) (hy _) (Nat.cast_nonneg _) hm
    _ = 64*C*L P.card*(E.card:ℝ)^2*M := by
      simp_rw [← sum_mul,← mul_sum,bin_sum]
      rw [← sum_mul,bin_sum]; ring
    _ ≤ _ := by gcongr; exact he.trans v.sub

end Board
end Erdos89.Classes

end
end
