import Mathlib
import Conjectures.Erdos.P89.WideSteps

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- DepthSelection -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {X : ℂ → ι} {Y : ℂ → κ} {tag : Motion → α} {N : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def determined (A : Finset Comparison) (X : ℂ → ι) (Y : ℂ → κ) (tag : Motion → α) :=
  ∀ z ∈ A, ∀ w ∈ A, X z.1.1 = X w.1.1 → X z.1.2 = X w.1.2 →
    Y z.2.1 = Y w.2.1 → Y z.2.2 = Y w.2.2 → tag (ofPair z) = tag (ofPair w)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def weighty (P : Finset ℂ) (X : ℂ → ι) (N : ℝ) (x : ℂ) :=
  (P.card:ℝ) ≤ loads P X x * N

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def occupied (P : Finset ℂ) (X : ℂ → ι) (N : ℝ) :=
  (P.image X).filter fun i => (P.card:ℝ) ≤ freq P X i * N

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem occupied_card (hn : 0 < P.card) (X : ℂ → ι) (hN : 0 ≤ N) :
    ((occupied P X N).card:ℝ) ≤ N :=
  supported_card (Nat.cast_pos.mpr hn) le_rfl hN (fun _ hi => (mem_filter.mp hi).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weighty.mem {x : ℂ} (h : weighty P X N x) (hx : x ∈ P) :
    X x ∈ occupied P X N := mem_filter.mpr ⟨mem_image_of_mem _ hx,h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weighty.mono {x : ℂ} (h : weighty P X N x) (he : N ≤ B) :
    weighty P X B x :=
  le_trans h (mul_le_mul_of_nonneg_left he (freq_nonneg ..))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem codes (hn : 0 < P.card) (a : A ⊆ Motion.all P)
    (t : determined A X Y tag) (hN : 0 ≤ N)
    (hf : ∀ z ∈ A, weighty P X N z.1.1 ∧ weighty P X N z.1.2 ∧
      weighty P Y N z.2.1 ∧ weighty P Y N z.2.2) :
    ((A.image fun z => tag (ofPair z)).card:ℝ) ≤ N^4 := by
  let f := fun z : Comparison => ((X z.1.1,X z.1.2),(Y z.2.1,Y z.2.2))
  let U := occupied P X N
  let V := occupied P Y N
  have hh : A.image f ⊆ (U ×ˢ U) ×ˢ (V ×ˢ V) := by
    apply image_subset_iff.mpr
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hf z hz
    obtain ⟨hs,ht,_⟩ := mem_comparisons.mp (a hz)
    obtain ⟨hs₁,hs₂,-⟩ := mem_offDiag.mp hs
    obtain ⟨ht₁,ht₂,-⟩ := mem_offDiag.mp ht
    exact mem_product.mpr ⟨mem_product.mpr ⟨h₁.mem hs₁,h₂.mem hs₂⟩,
      mem_product.mpr ⟨h₃.mem ht₁,h₄.mem ht₂⟩⟩
  have hx : ((A.image f).card:ℝ) ≤ N^4 := by
    apply (Nat.cast_le.mpr (card_le_card hh)).trans
    simp only [card_product,Nat.cast_mul]
    rw [show N^4=N*N*(N*N) by ring]
    have := occupied_card hn X hN
    have := occupied_card hn Y hN
    exact mul_le_mul (mul_le_mul (occupied_card hn X hN) (occupied_card hn X hN)
      (Nat.cast_nonneg _) hN) (mul_le_mul (occupied_card hn Y hN) (occupied_card hn Y hN)
      (Nat.cast_nonneg _) hN) (by positivity) (by positivity)
  rw [← mul_one (N^4)]
  apply Spatial.image_by _ hx zero_le_one
  intro T ht he
  suffices (T.image fun z => tag (ofPair z)).card ≤ 1 by exact_mod_cast this
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
  have e := he z hz w hw
  simp only [f,Prod.mk.injEq] at e
  exact t _ (ht hz) _ (ht hw) e.1.1 e.1.2 e.2.1 e.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weighty.alloc {x : ℂ} (h : weighty P X N x) (h₀ : 2*N*Z^2 ≤ H) :
    2*P.card*Z^2 ≤ H*loads P X x := by
  linarith only [mul_le_mul_of_nonneg_right (show (P.card:ℝ) ≤ loads P X x * N from h)
    (sq_nonneg Z),mul_le_mul_of_nonneg_right h₀ (show 0 ≤ loads P X x from freq_nonneg ..)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weighty.fit {x y : ℂ} (h : weighty P X N x) (hN : 0 ≤ N)
    (e : comparable Z (loads P X x) (loads P Y y)) :
    weighty P Y (N*Z^4) y := by
  unfold weighty at *
  linarith only [h,mul_le_mul_of_nonneg_right e.1 hN]

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {X : ℂ → ι} {Y : ℂ → κ} {tag : Motion → α} {N : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem weighty.move {x y : ℂ} (r : Regular P C H)
    (h : weighty P X N x) (hN : 0 ≤ N) (h₀ : 2*N*Z^2 ≤ H)
    (e : shield P H Z (loads P X x) (loads P Y y)) :
    weighty P Y (N*Z^4) y :=
  h.fit hN (e ((h.alloc h₀).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (freq_nonneg ..)) (by linarith [r.size] : 0 ≤ H))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shield.symm {a b : ℝ} (h : shield P H Z a b) : shield P H Z b a := by
  intro he
  rw [add_comm] at he
  exact ⟨(h he).2,(h he).1⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tag_bound (r : Regular P C H) (a : Both P H A) (b : Link A X Y)
    (t : determined A X Y tag) (hz : 2 ≤ Z) (hN : 0 ≤ N)
    (h₀ : 2*N*Z^6 ≤ H) (hs : ∀ z ∈ A, weighty P X N z.1.1) :
    ∃ F ⊆ A, (A.card:ℝ) ≤ F.card + 192*Z⁻¹*scale P C ∧
      ((F.image fun z => tag (ofPair z)).card:ℝ) ≤ (N*Z^8)^4 := by
  have hp : 0 < Z := by linarith
  have h₁ : 2*N*Z^2 ≤ H := le_trans (by gcongr; linarith; norm_num) h₀
  have h₂ : 2*(N*Z^4)*Z^2 ≤ H := by linarith only [h₀]
  have h₃ : N ≤ N*Z^8 := le_mul_of_one_le_right hN (one_le_pow₀ (by linarith))
  have h₄ : N*Z^4 ≤ N*Z^8 := by gcongr; linarith; norm_num
  obtain ⟨D,hd,he,he'⟩ := retain (protect P H Z X Y) (F:=A)
    (d:=64*Z⁻¹*scale P C) fun _ hs =>
      protection_cost r (a.direct.mono hs) (b.direct.mono hs) hz
  obtain ⟨E,ht,hf,hf'⟩ := retain_image (F:=D) opposite_injective (protect P H Z X Y)
    (d:=64*Z⁻¹*scale P C) fun _ hs => protection_cost r
      (a.other.mono (hs.trans (image_mono _ hd))) (b.other.mono (hs.trans (image_mono _ hd))) hz
  obtain ⟨F,hu,hg,hg'⟩ := retain_image (F:=E) Cells.flip_inj (protect P H Z X Y)
    (d:=64*Z⁻¹*scale P C) fun _ hs => protection_cost r
      (a.flip.mono (hs.trans (image_mono _ (ht.trans hd))))
      (b.flip.mono (hs.trans (image_mono _ (ht.trans hd)))) hz
  have hv := hu.trans (ht.trans hd)
  refine ⟨F,hv,by linarith only [he',hf',hg'],?_⟩
  apply codes r.nonempty (hv.trans a.direct.all)
    (show determined F X Y tag from fun _ h _ h' => t _ (hv h) _ (hv h')) (by positivity)
  intro z hz
  have hx := hs _ (hv hz)
  have hh : weighty P Y (N*Z^4) z.2.1 := hx.move r hN h₁ (he _ (ht (hu hz)))
  have hi : weighty P Y (N*Z^4) z.2.2 := hx.move r hN h₁ (hf _ (hu hz))
  refine ⟨hx.mono h₃,?_,hh.mono h₄,hi.mono h₄⟩
  rw [show N*Z^8 = N*Z^4*Z^4 by ring]
  exact hh.move r (by positivity) h₂ (shield.symm (hg _ hz))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tag_cost (r : Regular P C H) (a : Both P H A) (b : Link A X Y)
    (t : determined A X Y tag) (hz : 2 ≤ Z) (hN : 0 ≤ N)
    (h₀ : 2*N*Z^6 ≤ H) (hs : ∀ z ∈ A, weighty P X N z.1.1)
    (hd : 0 ≤ δ)
    (hm : ∀ F ⊆ A, (∀ z ∈ F, ∀ w ∈ F, tag (ofPair z) = tag (ofPair w)) →
      (F.card:ℝ) ≤ δ) :
    (A.card:ℝ) ≤ (N*Z^8)^4 * δ + 192*Z⁻¹*scale P C := by
  obtain ⟨F,hF,h₁,h₂⟩ := tag_bound r a b t hz hN h₀ hs
  exact h₁.trans (add_le_add (Spatial.count_by (f:=fun z => tag (ofPair z))
    (fun _ hx => mem_image_of_mem (fun z => tag (ofPair z)) hx) h₂ hd (fun _ he => hm _ (he.trans hF))) le_rfl)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def threshold (P : Finset ℂ) (C Z : ℝ) := 1024*Z⁻¹*scale P C

structure Bed (P U V : Finset ℂ) (I : Finset α) (F : α → Finset Segment)
    (C H K Q Z : ℝ) : Prop extends Regular P C H where
  side₁ : U ⊆ P
  side₂ : V ⊆ P
  base : 1024 ≤ Z
  broad : 256 ≤ Q
  big₁ : 2*(P.card:ℝ) ≤ Z*U.card
  big₂ : 2*(P.card:ℝ) ≤ Z*V.card
  room : K^2 ≤ H
  cap : K ≤ P.card
  tests : Tests P H K (Q^2) (threshold P C Z) (U ×ˢ V) I F

structure Room (K Z B : ℝ) : Prop where
  base : 1024 ≤ Z
  large : Z^1000 ≤ B
  space : B^512 ≤ K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Room.zpos (h : Room K Z B) : 0 < Z := by linarith [h.base]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Room.pow (h : Room K Z B) {i : ℕ} (hi : i ≤ 1000) : Z^i ≤ B :=
  (pow_le_pow_right₀ (by linarith [h.base] : 1 ≤ Z) hi).trans h.large

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Room.ge (h : Room K Z B) : Z ≤ B := by simpa using h.pow (i:=1) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Room.bpos (h : Room K Z B) : 0 < B := h.zpos.trans_le h.ge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Room.ble (h : Room K Z B) : 1024 ≤ B := h.base.trans h.ge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Room.out (h : Room K Z B) {i : ℕ} (hi : i ≤ 512) : B^i ≤ K :=
  (pow_le_pow_right₀ (by linarith [h.ble] : 1 ≤ B) hi).trans h.space

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Room.top (h : Room K Z B) : B ≤ K := by simpa using h.out (i:=1) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Room.kpos (h : Room K Z B) : 0 < K := h.bpos.trans_le h.top

variable (a : Bed P U V I F C H K Q Z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.zpos (a : Bed P U V I F C H K Q Z) : 0 < Z := by linarith [a.base]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.npos (a : Bed P U V I F C H K Q Z) : (0:ℝ) < P.card :=
  Nat.cast_pos.mpr a.nonempty

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.first (a : Bed P U V I F C H K Q Z) : U.Nonempty := by
  apply card_pos.mp
  exact Nat.cast_pos.mp (pos_of_mul_pos_right
    ((by linarith [a.npos] : (0:ℝ) < 2*P.card).trans_le a.big₁) a.zpos.le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.large (a : Bed P U V I F C H K Q Z) (h : Room K Z B) :
    K ≤ H := (le_self_pow₀ (by linarith [h.ble,h.top] : 1 ≤ K) (by decide)).trans a.room

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.lowCost (a : Bed P U V I F C H K Q Z) {M : ℝ} (hm : M ≤ 1024) :
    M*Z⁻¹*scale P C ≤ threshold P C Z :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
    (inv_nonneg.mpr a.zpos.le)) (scale_nn P a.pos)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.mass (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    {X : ℂ → ι} {v : ℝ} (hb : AlignedOn P H (U ×ˢ V) X I F)
    (hv : Median U (loads P X) v) (hm : (P.card:ℝ)*Z^16 ≤ K*v) :
    Most U Q 2 (fun x => Band (Z^16) v (loads P X x)) ∧
    Most V Q 2 (fun x => Band (Z^16) v (loads P X x)) := by
  have hz := h.zpos
  have hp : 0 < v := pos_of_mul_pos_right
    ((mul_pos a.npos (pow_pos hz 16)).trans_le hm) h.kpos.le
  have hh := a.tests.hits a.toRegular hb (by linarith [a.base]) (a.lowCost (by norm_num))
    (by linarith [h.ble,h.top]) (by linarith [a.broad])
  apply hh.bands (by linarith [a.size]) (by linarith [a.base]) (by linarith [a.broad]) hv
  apply le_trans _ (hm.trans (mul_le_mul_of_nonneg_right (a.large h) hp.le))
  rw [show (16:ℕ) = 2+14 by decide,pow_add,← mul_assoc]
  have : 2 ≤ Z^2 := by nlinarith [a.base]
  linarith only [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ P.card*Z^14)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.fire (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    {U' V' : Finset ℂ} (hu : U' ⊆ U) (hv : V' ⊆ V)
    (hs : U.card ≤ 256*U'.card) (ht : V.card ≤ 256*V'.card) :
    ∃ i ∈ I, Many P H (threshold P C Z) (U' ×ˢ V') (F i) := by
  apply a.tests _ (product_subset_product hu hv) ((Tiled.rect _ _).mono (by linarith [h.ble,h.top]))
  have h₁ : (U.card:ℝ) ≤ 256*U'.card := by exact_mod_cast hs
  have h₂ : (V.card:ℝ) ≤ 256*V'.card := by exact_mod_cast ht
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,sq,mul_mul_mul_comm]
  exact mul_le_mul (h₁.trans (mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg _)))
    (h₂.trans (mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    (mul_nonneg (by linarith [a.broad]) (Nat.cast_nonneg _))

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable [AddCommGroup ι] [AddCommGroup κ] {X Y : ℂ → ι}
    {pr q : ι →+ κ} {φ : Motion → ι ≃+ ι} {N : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem transports.mono (h : transports G U V X Y φ) {G' : Finset Motion} {U' V' : Finset ℂ}
    (hg : G' ⊆ G) (hu : U' ⊆ U) (hv : V' ⊆ V) : transports G' U' V' X Y φ :=
  fun _ g _ x h₁ _ y h₂ => h _ (hg g) _ (hu x) (hv h₁) _ (hu y) (hv h₂)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem TestWindow.fixed (r : Regular P C H) (a : Good P H A) (w : TestWindow P U H (δ^2) X pr q)
    (hu : U ⊆ P) (hf : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : ∀ g ∈ A.image ofPair, keeps (φ g) pr)
    (hk' : ∀ g ∈ A.image ofPair, keeps (φ g) q)
    (ha : ∀ z ∈ A, ∀ y ∈ A, agrees pr q (φ (ofPair z)) (φ (ofPair y)))
    (hd : 0 ≤ δ) (hd' : 2*δ^2 ≤ 1) :
    (A.card:ℝ) ≤ 128*δ*scale P C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · have := scale_nn P r.pos
    simp only [card_empty,Nat.cast_zero]; positivity
  apply cost_first r a _ hd
  apply w.cost (f:=left) r a hu Subset.rfl
    (fun _ hz => mem_product.mpr ⟨hf _ hz,(a.sides.inside _ hz).2⟩)
    h (hk' _ (mem_image_of_mem _ hy)) hk _ (sq_nonneg _) hd'
  intro g hg
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact ha _ hz _ hy

variable {X₀ Y₀ : ℂ → κ} {tag : Motion → α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem TestWindow.tagged (r : Regular P C H) (a : Both P H A) (w : TestWindow P U H (δ^2) X pr q)
    (hu : U ⊆ P) (hf : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : ∀ g ∈ A.image ofPair, keeps (φ g) pr)
    (hk' : ∀ g ∈ A.image ofPair, keeps (φ g) q)
    (b : Link A X₀ Y₀) (t : determined A X₀ Y₀ tag)
    (ha : ∀ z ∈ A, ∀ y ∈ A, tag (ofPair z) = tag (ofPair y) →
      agrees pr q (φ (ofPair z)) (φ (ofPair y)))
    (hz : 2 ≤ Z) (hN : 0 ≤ N) (h₀ : 2*N*Z^6 ≤ H)
    (hs : ∀ z ∈ A, weighty P X₀ N z.1.1)
    (hd : 0 ≤ δ) (hd' : 2*δ^2 ≤ 1) :
    (A.card:ℝ) ≤ (N*Z^8)^4 * (128*δ*scale P C) + 192*Z⁻¹*scale P C := by
  have := scale_nn P r.pos
  apply tag_cost r a b t hz hN h₀ hs (by positivity)
  intro F hF he
  have hh := image_mono ofPair hF
  exact w.fixed r (a.direct.mono hF) hu (fun _ hz => hf _ (hF hz))
    (h.mono hh Subset.rfl Subset.rfl) (fun _ hg => hk _ (hh hg))
    (fun _ hg => hk' _ (hh hg)) (fun _ hx _ hy => ha _ (hF hx) _ (hF hy) (he _ hx _ hy)) hd hd'

structure Ladder (P U V : Finset ℂ) (I : Finset α) (F : α → Finset Segment)
    (H B : ℝ) (X : ℕ → ℂ → ι) (pr : ι →+ ι) : Prop where
  step : ∀ m, pr ∘ X (m+1) = X m
  first : ((U.image (X 1)).card:ℝ) ≤ B
  deep : ∀ᶠ m : ℕ in Filter.atTop, Set.InjOn (X m) (P : Set ℂ)
  align : ∀ m, AlignedOn P H (U ×ˢ V) (X m) I F
  angles : ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ U ×ˢ V) →
    (∀ z ∈ A, z.2 ∈ F i) → ∀ m : ℕ, ∃ (Y W : ℂ → ι) (φ : Motion → ι ≃+ ι)
      (tag : Motion → ι → ι), Link A (X 1) Y ∧ determined A (X 1) Y tag ∧
      transports (A.image ofPair) U P (X (m+1)) W φ ∧
      (∀ g ∈ A.image ofPair, keeps (φ g) pr) ∧
      ∀ z ∈ A, ∀ y ∈ A, tag (ofPair z) = tag (ofPair y) →
        agrees pr (AddMonoidHom.id ι) (φ (ofPair z)) (φ (ofPair y))

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable {N : ℝ} {U' : Finset ℂ} {X : ℂ → ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sum_loads (hu : U ⊆ P) (hn : 0 ≤ N)
    (he : ∀ x ∈ U, loads P X x*N ≤ B) :
    (U.card:ℝ)*N ≤ (U.image X).card * B := by
  rw [← freq_sum (show ∀ x ∈ U, X x ∈ U.image X from fun _ h => mem_image_of_mem _ h),
    sum_mul,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu))) hn) (he _ hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.many_heavy (a : Bed P U V I F C H K Q Z) (hn : 0 < N)
    (he : 8*Z*(U.image X).card ≤ N) : Most U 16 1 (weighty P X N) := by
  intro E hE hh
  have hz := a.zpos
  have hc := sum_loads (X:=X) (hE.trans a.side₁) hn.le
    (B:=P.card) (fun _ h => le_of_not_ge (hh _ h))
  have ht := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (image_mono X hE))
  rw [one_mul]
  apply le_of_mul_le_mul_right _ hn
  linarith only [hc,mul_le_mul_of_nonneg_right a.big₁ (Nat.cast_nonneg (α:=ℝ) (U.image X).card),
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) U.card),
    mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) P.card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem last_index (p : ℕ → Prop) (h : p 1) (he : ∀ᶠ m : ℕ in Filter.atTop, ¬p m) :
    ∃ m : ℕ, 1 ≤ m ∧ p m ∧ ¬p (m+1) := by
  obtain ⟨b,hb⟩ := Filter.eventually_atTop.mp he
  let n := b+1
  have hn : 1 ≤ n := by omega
  refine ⟨Nat.findGreatest p n,Nat.le_findGreatest hn h,Nat.findGreatest_spec hn h,?_⟩
  by_cases hc : Nat.findGreatest p n+1 ≤ n
  · exact Nat.findGreatest_is_greatest (by omega) hc
  · exact hb _ (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.median_min (a : Bed P U V I F C H K Q Z) {v : ℝ}
    (he : Most U 16 1 (weighty P X N)) (hn : 0 ≤ N)
    (hv : Median U (loads P X) v) : (P.card:ℝ) ≤ v*N := by
  by_contra! hs
  have hh := he _ (filter_subset (fun i => loads P X i ≤ v) U)
    (fun _ hx => not_le.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mem_filter.mp hx).2 hn) hs))
  have := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr a.first)
  linarith only [hv.below,hh,this]

variable [AddCommGroup ι] {X : ℕ → ℂ → ι} {pr : ι →+ ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Ladder.light (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) : Most U 16 1 (weighty P (X 1) (B^2)) := by
  have hp := h.bpos
  apply a.many_heavy (by positivity)
  rw [sq B]
  exact mul_le_mul ((by linarith [h.base,mul_le_mul_of_nonneg_left h.base h.zpos.le] : 8*Z ≤ Z^2).trans
    (h.pow (by decide))) l.first (Nat.cast_nonneg _) hp.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Ladder.last (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ v w : ℝ, Median U (loads P (X m)) v ∧
      Median U (loads P (X (m+1))) w ∧ (P.card:ℝ) ≤ v*B^256 ∧ w*B^256 < P.card := by
  have hp := h.bpos
  let p := fun m => ∃ v, Median U (loads P (X m)) v ∧ (P.card:ℝ) ≤ v*B^256
  have h₁ : p 1 := by
    obtain ⟨v,hv⟩ := exists_median a.first (loads P (X 1))
    have hh := a.median_min (l.light a h) (sq_nonneg _) hv
    have hv' : 0 ≤ v := nonneg_of_mul_nonneg_left (a.npos.le.trans hh) (by positivity)
    exact ⟨_,hv,hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by linarith [h.ble] : 1 ≤ B) (by decide)) hv')⟩
  have he : ∀ᶠ m : ℕ in Filter.atTop, ¬p m := by
    filter_upwards [l.deep] with m hm
    rintro ⟨v,hv,hv'⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv.value
    have ht : loads P (X m) x ≤ 1 := by
      unfold loads freq
      rw [Nat.cast_le_one]
      exact card_le_one.mpr fun y hy z hz => hm (mem_filter.mp hy).1 (mem_filter.mp hz).1
        ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
    have hh : B^256 < B^512 :=
      pow_lt_pow_right₀ (by linarith [h.ble]) (by decide)
    linarith only [hv',hh,h.space,a.cap,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ B^256)]
  obtain ⟨m,hm,⟨v,hv,hv'⟩,hh⟩ := last_index p h₁ he
  obtain ⟨w,hw⟩ := exists_median a.first (loads P (X (m+1)))
  exact ⟨m,hm,v,w,hv,hw,hv',lt_of_not_ge fun ht => hh ⟨_,hw,ht⟩⟩

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable {v w : ℝ} {m : ℕ} {U' : Finset ℂ} {X : ℕ → ℂ → ι}
    [AddCommGroup ι] {pr : ι →+ ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.margin (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (hv : (P.card:ℝ) ≤ v*B^256) : (P.card:ℝ)*Z^16 ≤ K*v := by
  have hp := h.bpos
  have h₀ : 0 ≤ v := nonneg_of_mul_nonneg_left (a.npos.le.trans hv) (by positivity)
  calc
    _ ≤ v*B^256*B := mul_le_mul hv (h.pow (by decide)) (by positivity) (by positivity)
    _ = B^257*v := by rw [show (257:ℕ)=256+1 by decide,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.out (by decide)) h₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Ladder.jump_set (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) (hv : Median U (loads P (X m)) v)
    (hw : Median U (loads P (X (m+1))) w) (hx : (P.card:ℝ) ≤ v*B^256)
    (hy : w*B^256 < P.card) (hz : (P.card:ℝ) ≤ v*B^128) :
    ∃ D ⊆ U, U.card ≤ 4*D.card ∧ (∀ x ∈ D, weighty P (X 1) (B^2) x) ∧
      (∀ x ∈ D, weighty P (X m) (B^129) x) ∧
      (∀ x ∈ D, loads P (X (m+1)) x * B^256 ≤ P.card) := by
  have hp := h.bpos
  have hm := (a.mass h (l.align _) hv (a.margin h hx)).1
  have ht : Most U 16 1 (weighty P (X m) (B^129)) := by
    intro D hd he
    have h₀ := hm D hd (by
      intro x hx' hb
      apply he _ hx'
      apply le_trans hz
      have h₁ := hb.1.trans (mul_le_mul_of_nonneg_right (h.pow (by decide))
        (show 0 ≤ loads P (X m) x from freq_nonneg ..))
      rw [show (129:ℕ)=128+1 by decide,pow_succ]
      exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ B^128)).trans_eq (by ring))
    linarith only [h₀,mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg (α:=ℝ) D.card),
      Nat.cast_nonneg (α:=ℝ) D.card]
  let E := U.filter fun x => loads P (X (m+1)) x ≤ w
  let good := fun x => weighty P (X 1) (B^2) x ∧ weighty P (X m) (B^129) x
  let D := E.filter good
  have h₁ : D ⊆ U := (filter_subset ..).trans (filter_subset ..)
  have h₂ (x) (hx : x ∈ D) : good x := (mem_filter.mp hx).2
  refine ⟨D,h₁,?_,fun _ hx => (h₂ _ hx).1,fun _ hx => (h₂ _ hx).2,?_⟩
  · have hh := ((l.light a h).inter ht) _ (sdiff_subset.trans (filter_subset _ U) : E \ D ⊆ U)
      fun x hx hg => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hg⟩)
    have he : (U.card:ℝ) ≤ 2*E.card := hw.below
    have hd := card_sdiff_add_card_eq_card (filter_subset good E)
    have h₃ : ((E \ D).card:ℝ) + D.card = E.card := by exact_mod_cast hd
    suffices (U.card:ℝ) ≤ 4*D.card by exact_mod_cast this
    linarith only [hh,he,h₃,Nat.cast_nonneg (α:=ℝ) U.card]
  · intro x hx
    exact (mul_le_mul_of_nonneg_right (mem_filter.mp (mem_filter.mp hx).1).2
      (by positivity : 0 ≤ B^256)).trans hy.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Ladder.window (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) (hs : U' ⊆ U)
    (hx : ∀ x ∈ U', weighty P (X m) (B^129) x)
    (hy : ∀ x ∈ U', loads P (X (m+1)) x * B^256 ≤ P.card) :
    TestWindow P U' H ((B^16)⁻¹^2) (X (m+1)) pr (AddMonoidHom.id ι) := by
  have hp := h.bpos
  have hb : 1 ≤ B := by linarith [h.ble]
  have h₁ : ((U'.image (X m)).card:ℝ) ≤ B^129 := by
    apply supported_card (f:=X m) a.npos le_rfl (by positivity)
    intro i hi
    obtain ⟨x,hh,rfl⟩ := mem_image.mp hi
    exact hx _ hh
  constructor <;> rw [l.step]
  · rw [inv_pow,← pow_mul,le_inv_mul_iff₀ (by positivity)]
    calc
      _ ≤ B^32*(B*B^129) := by gcongr <;> norm_num <;> linarith [h.ble]
      _ = B^162 := by ring
      _ ≤ H := (h.out (by decide)).trans (a.large h)
  · intro x h'
    have hv : freq U' ((AddMonoidHom.id ι) ∘ X (m+1)) ((AddMonoidHom.id ι) (X (m+1) x)) ≤
        loads P (X (m+1)) x := by
      change freq U' (X (m+1)) _ ≤ _
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hs.trans a.side₁)))
    rw [← pow_mul,inv_pow,← pow_mul,le_inv_mul_iff₀ (by positivity)]
    apply le_trans _ (hy x h')
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul h₁ hv (freq_nonneg ..)
      (by positivity)) (by positivity : 0 ≤ B^(16*(2*2))))
    rw [← mul_assoc,← pow_add,mul_comm _ (loads _ _ _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide)) (freq_nonneg ..)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Room.cost (h : Room K Z B) (hs : 0 ≤ s) :
    (B^2*Z^8)^4 * (128*(B^16)⁻¹*s) + 192*Z⁻¹*s ≤ 1024*Z⁻¹*s := by
  have hp := h.bpos
  have hz := h.zpos
  have he : (B^2*Z^8)^4 * (B^16)⁻¹ ≤ Z⁻¹ := by
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) hz,one_mul]
    calc
      _ ≤ (B^2*B)^4*B := by
        have : Z^8 ≤ B := h.pow (by decide)
        have := h.ge
        gcongr
      _ = B^13 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith [h.ble]) (by decide)
  linarith only [mul_le_mul_of_nonneg_right he hs,mul_nonneg (inv_nonneg.mpr hz.le) hs]

variable {m : ℕ} {v w : ℝ} {X : ℕ → ℂ → ι}
    [AddCommGroup ι] {pr : ι →+ ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Ladder.smooth (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) (hv : Median U (loads P (X m)) v)
    (hw : Median U (loads P (X (m+1))) w) (hx : (P.card:ℝ) ≤ v*B^256)
    (hy : w*B^256 < P.card) : v*B^128 < P.card := by
  by_contra! hz
  obtain ⟨D,hd,h₁,h₂,h₃,h₄⟩ := l.jump_set a h hv hw hx hy hz
  have hp := h.bpos
  obtain ⟨i,hi,A,b,hs,ht,hA⟩ := a.fire h hd (show V ⊆ V from Subset.rfl) (by omega) (by omega)
  obtain ⟨Y,W,φ,t,hl,he,hf,hk,hh⟩ := l.angles _ hi A b
    (fun _ hz => product_subset_product hd Subset.rfl (hs _ hz)) ht m
  have hf' (z) (hz : z ∈ A) := (mem_product.mp (hs z hz)).1
  have h₀ : 2*B^2*Z^6 ≤ H := calc
    _ ≤ B*B^2*B := by
      have : Z^6 ≤ B := h.pow (by decide)
      have : 2 ≤ B := by linarith [h.ble]
      gcongr
    _ = B^4 := by ring
    _ ≤ _ := (h.out (by decide)).trans (a.large h)
  have hv' : 2*((B^16)⁻¹)^2 ≤ 1 := by
    rw [inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul,← pow_mul]
    exact le_trans (by linarith [h.ble] : 2 ≤ B)
      (le_self_pow₀ (by linarith [h.ble]) (by decide))
  have ht' := (l.window a h hd h₃ h₄).tagged a.toRegular b (hd.trans a.side₁) hf'
    (hf.mono Subset.rfl hd Subset.rfl) hk
    (fun g _ x => (map_eq_zero_iff (φ g) (φ g).injective)) hl he hh
    (by linarith [a.base]) (sq_nonneg B) h₀ (fun _ hz => h₂ _ (hf' _ hz)) (by positivity) hv'
  exact hA.not_ge (ht'.trans (h.cost (scale_nn P a.pos)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def depthRange (P : Finset ℂ) (B : ℝ) (X : ℂ → ι) (x : ℂ) :=
  weighty P X (B^257) x ∧ loads P X x * B^127 ≤ P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Ladder.depth (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (l : Ladder P U V I F H B X pr) :
    ∃ m : ℕ, 1 ≤ m ∧ Most U Q 2 (depthRange P B (X m)) := by
  obtain ⟨m,hm,v,w,hv,hw,hx,hy⟩ := l.last a h
  have h₀ := l.smooth a h hv hw hx hy
  have hp := h.bpos
  have hz := h.zpos
  have hv' : 0 ≤ v := nonneg_of_mul_nonneg_left (a.npos.le.trans hx) (by positivity)
  refine ⟨_,hm,((a.mass h (l.align _) hv (a.margin h hx)).1).mono ?_⟩
  intro x _ hh
  have hn : 0 ≤ loads P (X m) x := freq_nonneg ..
  constructor
  · have ht := hh.1.trans (mul_le_mul_of_nonneg_right (h.pow (by decide)) hn)
    apply le_trans hx
    exact (mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ B^256)).trans_eq (by ring)
  · have ht := hh.2.trans (mul_le_mul_of_nonneg_right (h.pow (by decide)) hv')
    exact (mul_le_mul_of_nonneg_right ht
      (by positivity : 0 ≤ B^127)).trans ((by ring : B*v*B^127 = v*B^128).le.trans h₀.le)

end Erdos89.Local

end
end


/- BurstCount -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable {N M : ℝ} {J : Finset κ} {X : ℂ → ι} {v : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Most.all {p : κ → ℂ → Prop} (hq : 0 < Q)
    (h : ∀ i ∈ J, Most U Q M (p i)) :
    Most U Q (J.card*M) (fun x => ∀ i ∈ J, p i x) := by
  intro E he ho
  have h₀ : (E.card:ℝ) ≤ J.card * (M*U.card/Q) := by
    apply cover_cost (fun i x => ¬p i x)
    · intro x hx
      simpa using ho x hx
    · intro i hi T ht hh
      exact (le_div_iff₀' hq).mpr (h _ hi T (ht.trans he) hh)
  rw [← mul_div_assoc,le_div_iff₀' hq,← mul_assoc] at h₀
  exact h₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Most.inter_many {p : ℂ → Prop} (hq : 0 < Q) (hk : 4*M ≤ Q)
    (h : Most U Q M p) {T : Finset ℂ} (ht : T ⊆ U) (hh : (U.card:ℝ) ≤ 2*T.card) :
    ∃ D ⊆ T, (U.card:ℝ) ≤ 4*D.card ∧ ∀ x ∈ D, p x := by
  refine ⟨T.filter p,filter_subset ..,?_,fun _ hx => (mem_filter.mp hx).2⟩
  have h₀ := h _ ((filter_subset _ T).trans ht) fun _ hx => (mem_filter.mp hx).2
  have h₁ := congrArg (Nat.cast (R:=ℝ)) (card_filter_add_card_filter_not (s:=T) p)
  rw [Nat.cast_add] at h₁
  apply le_of_mul_le_mul_left _ hq
  linarith only [h₀,congrArg (Q * ·) h₁,mul_le_mul_of_nonneg_right hk
    (Nat.cast_nonneg (α:=ℝ) U.card),mul_le_mul_of_nonneg_left hh hq.le]

structure JointInfo (P U : Finset ℂ) (B N : ℝ) (X : ℂ → ι) : Prop where
  support : ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ N
  narrow : ∀ V ⊆ U, U.card ≤ 4*V.card → B ≤ (V.image X).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.joint_min (a : Bed P U V I F C H K Q Z)
    (hv : Median U (loads P X) v)
    (h : ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ N) :
    (P.card:ℝ) ≤ 2*Z*N*v := by
  obtain ⟨D,hd,he,hh⟩ := h
  let T := U.filter fun i => loads P X i ≤ v
  have ht : T ⊆ U := filter_subset ..
  have hs : T \ D ⊆ U \ D := sdiff_subset_sdiff ht Subset.rfl
  have he' := card_le_card hs
  have hl : (U.card:ℝ) ≤ 4*(T ∩ D).card := by
    have ht' : U.card ≤ 2*T.card := by exact_mod_cast hv.below
    have hc := card_sdiff_add_card_inter T D
    exact_mod_cast (show U.card ≤ 4*(T ∩ D).card by omega)
  have hn : 0 ≤ v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv.value
    exact freq_nonneg ..
  have hp := a.zpos
  have hc := sum_loads (X:=X) ((inter_subset_left (s₂:=D)).trans (ht.trans a.side₁))
    (N:=1) zero_le_one (B:=v)
    (fun _ hx => by rw [mul_one]; exact (mem_filter.mp (mem_inter.mp hx).1).2)
  have hy := (Nat.cast_le.mpr (card_le_card (image_mono X (inter_subset_right (s₁:=T))))).trans hh
  rw [mul_one] at hc
  have h' := mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_right hy hn))
    (by norm_num : (0:ℝ) ≤ 4)
  linarith only [a.big₁,mul_le_mul_of_nonneg_left (hl.trans h') hp.le]

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable {β : Type*} [Fintype β] [DecidableEq β] {G : β → Type*}
    [∀ i, AddCommGroup (G i)] [∀ i, DecidableEq (G i)] {X : ℂ → ∀ i, G i}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem joint_support (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (hq : 8*(Fintype.card β:ℝ) ≤ Q)
    (hx : ∀ i, Most U Q 2 (depthRange P B (fun x => X x i))) :
    ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ (B^257) ^ (Fintype.card β) := by
  let p := fun x => ∀ i ∈ (univ : Finset β), depthRange P B (fun x => X x i) x
  let D := U.filter p
  have hp : Most U Q ((univ : Finset β).card * (2:ℝ)) p :=
    Most.all (by linarith [a.broad]) (fun _ _ => hx _)
  refine ⟨D,filter_subset ..,?_,?_⟩
  · have he := hp (U \ D) sdiff_subset fun x hh hx =>
      (mem_sdiff.mp hh).2 (mem_filter.mpr ⟨(mem_sdiff.mp hh).1,hx⟩)
    rw [card_univ] at he
    suffices (4:ℝ)*(U \ D).card ≤ U.card by exact_mod_cast this
    have ht : 0 < Q := by linarith [a.broad]
    exact le_of_mul_le_mul_left
      (by linarith only [he,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) U.card)]) ht
  · let s := fun i => occupied P (fun x => X x i) (B^257)
    have hs : D.image X ⊆ Fintype.piFinset s := by
      intro y hy
      obtain ⟨x,hh,rfl⟩ := mem_image.mp hy
      obtain ⟨hu,h₀⟩ := mem_filter.mp hh
      exact Fintype.mem_piFinset.mpr fun i => (h₀ i (mem_univ _)).1.mem (a.side₁ hu)
    apply (Nat.cast_le.mpr (card_le_card hs)).trans
    rw [Fintype.card_piFinset,Nat.cast_prod,← card_univ,← prod_const]
    have := h.bpos
    exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun _ _ =>
      occupied_card a.nonempty _ (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem joint_wide (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    {Y : ℂ → ι} (hY : Most U Q 2 (depthRange P B Y))
    {D : Finset ℂ} (hd : D ⊆ U) (he : U.card ≤ 4*D.card) :
    B^125 ≤ (D.image Y).card := by
  let E := D.filter (depthRange P B Y)
  have h₀ := hY (D \ E) (sdiff_subset.trans hd) fun _ hx hp =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hp⟩)
  have h₁ : (U.card:ℝ) ≤ 8*E.card := by
    have h₂ : ((D \ E).card:ℝ)+E.card = D.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show E ⊆ D from filter_subset ..)
    have h₃ : (U.card:ℝ) ≤ 4*D.card := by exact_mod_cast he
    linarith only [h₀,h₂,h₃,Nat.cast_nonneg (α:=ℝ) U.card,
      mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg (α:=ℝ) (D \ E).card)]
  have hz := h.zpos
  have hp := h.bpos
  have h₂ := sum_loads (X:=Y) ((show E ⊆ D from filter_subset ..).trans
    (hd.trans a.side₁)) (B:=P.card) (N:=B^127) (by positivity)
    (fun _ hx => (mem_filter.mp hx).2.2)
  have h₃ : (P.card:ℝ) ≤ E.card*B^2 := by
    have h₄ : 4*Z ≤ B^2 := by nlinarith [h.ge,h.base]
    linarith only [a.big₁,mul_le_mul_of_nonneg_left h₁ hz.le,
      mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) E.card)]
  have h₅ : ((E.image Y).card:ℝ) ≤ (D.image Y).card :=
    Nat.cast_le.mpr (card_le_card (image_mono _ (filter_subset ..)))
  exact le_of_mul_le_mul_right (by
    linarith only [h₂,mul_le_mul_of_nonneg_right h₅ a.npos.le,
      mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ B^125)]) a.npos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem simultaneous_depths (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (X : ∀ i, ℕ → ℂ → G i) (pr : ∀ i, G i →+ G i)
    (hl : ∀ i, Ladder P U V I F H B (X i) (pr i)) :
    ∃ m : β → ℕ, (∀ i, 1 ≤ m i) ∧
      ∀ i, Most U Q 2 (depthRange P B (X i (m i))) := by
  choose m hm he using fun i => (hl i).depth a h
  exact ⟨m,hm,he⟩

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable {N v : ℝ} {X : ℂ → ι} {D : Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Room.median_room (h : Room K Z B) (hn : 0 ≤ N) (hs : B*N ≤ K)
    (hr : R ≤ 2*Z*N) {i : ℕ} (hi : i ≤ 998) :
    Z^i*R ≤ K := by
  have hz := h.zpos
  have he : 2*Z^i*Z ≤ B := by
    calc
      _ ≤ Z*Z^i*Z := by
        have : 2 ≤ Z := by linarith [h.base]
        gcongr
      _ = Z^(i+2) := by rw [pow_add]; ring
      _ ≤ _ := h.pow (by omega)
  exact (mul_le_mul_of_nonneg_left hr (pow_nonneg hz.le i)).trans
    (by linarith only [mul_le_mul_of_nonneg_right he hn,hs])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Room.range (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (hn : 0 ≤ N) (hs : B*N ≤ K) (hp : 0 < R) (hr : R ≤ 2*Z*N) :
    Range P H R (Z^16) := by
  have hz := h.zpos
  have hz' : 2 ≤ Z := by linarith [h.base]
  refine ⟨hz'.trans (le_self_pow₀ (by linarith) (by decide)),hp,?_,a.nonempty⟩
  calc
    _ ≤ Z*R*(Z^16)^3 := by gcongr
    _ = Z^49*R := by ring
    _ ≤ _ := (h.median_room hn hs hr (by decide)).trans (a.large h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Band.balanced (h : Band (Z^16) v s) (hv : 0 < v) :
    Local.balanced (P.card/v) (Z^16) P.card s := by
  unfold Local.balanced
  rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hv,div_mul_eq_mul_div,div_le_iff₀ hv]
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α:=ℝ) P.card)],
    by linarith only [mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α:=ℝ) P.card)]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem band_side (h : Room K Z B) (hv : 0 < v)
    (hu : D ⊆ P) (hs : 2*(P.card:ℝ) ≤ Z*D.card)
    (he : Most D Q 2 (fun x => Band (Z^16) v (loads P X x))) (hq : 256 ≤ Q) :
    ∃ E ⊆ D, (D.card:ℝ) ≤ 2*E.card ∧ Side P E (P.card/v) (Z^16) X := by
  have hz := h.zpos
  have h₀ := he.half (by linarith) (by linarith)
  refine ⟨_,filter_subset ..,h₀,(filter_subset ..).trans hu,?_,
    fun _ hx => (mem_filter.mp hx).2.balanced hv⟩
  have hh := mul_le_mul_of_nonneg_left h₀ hz.le
  exact le_trans (by linarith only [hs,hh]) (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith [h.base] : 1 ≤ Z) (show (16:ℕ) ≠ 0 by decide)) (Nat.cast_nonneg _))

variable [AddCommGroup ι]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.patch (a : Bed P U V I F C H K Q Z) (h : Room K Z B)
    (hb : compatible P H (U ×ˢ V) X I F)
    (h₀ : ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ N)
    (hn : 0 ≤ N) (hs : B*N ≤ K) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, ∃ R : ℝ, U.card ≤ 4*U'.card ∧ V.card ≤ 4*V'.card ∧
      R ≤ 2*Z*N ∧ Range P H R (Z^16) ∧
      Patch P U' V' R (Z^16) X ((U' ∪ V').image X) := by
  obtain ⟨v,hv⟩ := exists_median a.first (loads P X)
  have hz := h.zpos
  have hx := a.joint_min hv h₀
  have hp : 0 < v := pos_of_mul_pos_right (a.npos.trans_le hx) (by positivity)
  have hr := (div_le_iff₀ hp).mpr hx
  have hR := h.range a hn hs (div_pos a.npos hp) hr
  have hm : (P.card:ℝ)*Z^16 ≤ K*v := by
    have he := h.median_room hn hs hr (show 16 ≤ 998 by decide)
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (Z^16)] at he
    exact he
  obtain ⟨hU,hV⟩ := a.mass h hb.aligned hv hm
  obtain ⟨U₀,hu,hu',cu⟩ := band_side h hp a.side₁ a.big₁ hU a.broad
  obtain ⟨V₀,hv,hv',cv⟩ := band_side h hp a.side₂ a.big₂ hV a.broad
  have hcost : 352*(Z^16)⁻¹*scale P C ≤ threshold P C Z := by
    apply le_trans _ (a.lowCost (M:=352) (by norm_num))
    have := scale_nn P a.pos
    gcongr
    exact le_self_pow₀ (by linarith [a.base]) (by decide)
  obtain ⟨D,hd,E,he,hl,ht,hp'⟩ := a.tests.patch a.toRegular hR hb (by rw [mul_comm]; exact h.median_room hn hs hr (by decide)) (by linarith [a.broad]) hcost hu hv hu' hv' cu cv
  have hh : U.card ≤ 2*U₀.card := by exact_mod_cast hu'
  have hh' : V.card ≤ 2*V₀.card := by exact_mod_cast hv'
  exact ⟨D,hd.trans hu,E,he.trans hv,_,by omega,by omega,hr,hR,hp'⟩

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable [AddCommGroup ι] {X : ℂ → ι} {T : Finset ι} {M N : ℝ}

structure Cloud (P U : Finset ℂ) (X : ℂ → ι) (T : Finset ι) (K D : ℝ) : Prop where
  large : 2 ≤ D
  nonempty : T.Nonempty
  size : (T.card:ℝ) ≤ K
  sub : U ⊆ P
  cover : U.image X ⊆ T
  diff : ((T-T).card:ℝ) ≤ D*T.card
  cap : ∀ i ∈ T, freq P X i * T.card ≤ D*P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Patch.cloud (h : Room K Z B) (r : Range P H R (Z^16))
    (a : Patch P U V R (Z^16) X T)
    (hn : 0 ≤ N) (hs : B*N ≤ K) (hr : R ≤ 2*Z*N) :
    Cloud P (U ∪ V) X T K (Z^5000) := by
  have hd := h.zpos
  have hz : 1 ≤ Z := by linarith [h.base]
  have h₀ := a.lower
  have h₁ := a.upper
  rw [← pow_mul] at h₀ h₁
  have ht : (0:ℝ) < T.card := pos_of_mul_pos_right (r.pos.trans_le h₀) (by positivity)
  refine ⟨le_trans (by linarith [h.base] : 2 ≤ Z) (le_self_pow₀ hz (by decide)),
    card_pos.mp (Nat.cast_pos.mp ht),h₁.trans ?_,a.sub,a.used,?_,?_⟩
  · rw [mul_comm]
    exact h.median_room hn hs hr (by decide)
  · apply a.diff.trans
    rw [← pow_mul]
    apply (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans
    rw [mul_right_comm,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by decide)) ht.le
  · intro i hi
    apply (mul_le_mul_of_nonneg_left h₁ (freq_nonneg P X i)).trans
    rw [← mul_assoc,mul_comm _ R]
    apply (mul_le_mul_of_nonneg_right (a.heavy i hi).2 (by positivity)).trans
    rw [mul_assoc,← pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by decide)) (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Cloud.small (c : Cloud P U X T K M) {k : ℕ}
    (hk : 0 < k) (hm : M ≤ exp k) : Additive.Small T k :=
  ⟨hk,c.nonempty,c.diff.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Cloud.scalar (c : Cloud P U X T K M) (i : ι) :
    freq U X i * T.card ≤ M*P.card := by
  by_cases hi : i ∈ T
  · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ c.sub))) (Nat.cast_nonneg _)) (c.cap _ hi)
  have he : U.filter (fun x => X x = i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact hi (c.cover (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩))
  have hm : 0 ≤ M := by linarith [c.large]
  simp only [freq,he,card_empty,Nat.cast_zero,zero_mul]
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Cloud.condense (c : Cloud P U X T K M) {W : Finset ℂ} (hw : W ⊆ U)
    {J : Finset ι} (ha : W.image X ⊆ J) :
    (W.card:ℝ)*T.card ≤ J.card*(M*P.card) := by
  rw [← freq_sum (show ∀ x ∈ W, X x ∈ J from fun _ hx => ha (mem_image_of_mem _ hx)),
    sum_mul,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (filter_subset_filter _ hw))) (Nat.cast_nonneg _)).trans (c.scalar _)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable [AddCommGroup ι] {X : ℂ → ι} {T : Finset ι} {M N : ℝ} {φ : ι ≃+ ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Mixed (T : Finset ι) (M : ℝ) (φ : ι ≃+ ι) :=
  ((T-T.image φ).card:ℝ) ≤ M^3*T.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def block (T : Finset ι) := (T+T)-(T+T)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def spanTwo (T : Finset ι) (φ : ι ≃+ ι) := block T + (block T).image φ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Cloud.mixed_one (c : Cloud P U X T K M) : Mixed T M (AddEquiv.refl ι) := by
  have he : T.image (AddEquiv.refl ι) = T := image_id
  unfold Mixed
  rw [he]
  exact c.diff.trans (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by linarith [c.large]) (by decide)) (Nat.cast_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem block.subset (h : T.Nonempty) (φ : ι ≃+ ι) :
    block T ⊆ spanTwo T φ := by
  obtain ⟨x,hx⟩ := h
  have he : (0:ι) ∈ block T := mem_sub.mpr
    ⟨_,add_mem_add hx hx,_,add_mem_add hx hx,sub_self _⟩
  intro y hy
  exact mem_add.mpr ⟨y,hy,φ 0,mem_image_of_mem _ he,by rw [map_zero,add_zero]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spanTwo.subset (T : Finset ι) (φ : ι ≃+ ι) :
    let W := T ∪ T.image φ
    T + spanTwo T φ - T ⊆ 5 • W - 5 • W := by
  intro W z hz
  obtain ⟨w,hw,b,hb,rfl⟩ := mem_sub.mp hz
  obtain ⟨a,ha,v,hv,rfl⟩ := mem_add.mp hw
  obtain ⟨u,hu,s,hs,rfl⟩ := mem_add.mp hv
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hu
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_sub.mp ht
  have h₀ : ∀ d ∈ T, ∀ e ∈ T+T, ∀ f ∈ T+T, d + (e + φ f) ∈ 5 • W := by
    intro d hd e he f hf
    have he' : e ∈ W+W := add_subset_add subset_union_left subset_union_left he
    have hf' : φ f ∈ W+W := by
      have hh := mem_image_of_mem φ hf
      rw [Finset.image_add] at hh
      exact add_subset_add subset_union_right subset_union_right hh
    rw [show (5:ℕ) = 1+(2+2) by rfl,add_smul,add_smul,one_smul,two_nsmul]
    exact add_mem_add (mem_union_left _ hd) (add_mem_add he' hf')
  exact mem_sub.mpr ⟨_,h₀ a ha x hx i hi,_,h₀ b hb y hy j hj,by rw [map_sub]; abel⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Cloud.growth (c : Cloud P U X T K M) (h : Mixed T M φ) :
    ((T + spanTwo T φ - T).card:ℝ) ≤ M^40*T.card := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.nonempty)
  have hm : 1 ≤ M := by linarith [c.large]
  let W := T ∪ T.image φ
  have hb : ((T-W).card:ℝ) ≤ M^4*T.card := by
    unfold W
    rw [sub_union]
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]
    have h₀ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm (show (3:ℕ) ≠ 0 by decide)) hp.le
    unfold Mixed at h
    linarith only [h₀,h,c.diff,mul_le_mul_of_nonneg_right c.large
      (mul_nonneg (pow_nonneg (zero_le_one.trans hm) 3) hp.le)]
  have hh := (NNRat.cast_le (K:=ℝ)).mpr
    (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub c.nonempty W 5 5)
  push_cast at hh
  apply (Nat.cast_le.mpr (card_le_card (spanTwo.subset T φ))).trans
  apply hh.trans
  rw [show M^40 = (M^4)^(5+5) by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ hp).mpr hb) _) hp.le

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable [AddCommGroup ι] [AddCommGroup κ] {X : ℂ → ι} {T J : Finset ι} {M N : ℝ}
    {pr q : ι →+ κ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def refines (q pr : ι →+ κ) := ∀ x y, q x = q y → pr x = pr y

structure Burst (T : Finset ι) (M : ℝ) (pr q : ι →+ κ) (N : ℝ) : Prop where
  ref : refines q pr
  dirs : ∃ φ : ι ≃+ ι, Mixed T M φ ∧ ∃ D ⊆ spanTwo T φ, N ≤ D.card ∧
    (∀ x ∈ D, pr x = 0) ∧ Set.InjOn q (D:Set ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem additive_inj (h : refines q pr) {D E : Finset ι}
    (hd : ∀ x ∈ D, pr x = 0) (hi : Set.InjOn q (D:Set ι))
    (he : Set.InjOn pr (E:Set ι)) (hj : ∀ x ∈ J, ∀ y ∈ J, q x = q y) :
    Set.InjOn (fun z => z.1+z.2.1-z.2.2)
      (E ×ˢ D ×ˢ J : Set (ι × ι × ι)) := by
  rintro ⟨u,x,a⟩ hu ⟨v,y,b⟩ hv e
  obtain ⟨hu,hx,ha⟩ := hu
  obtain ⟨hv,hy,hb⟩ := hv
  dsimp only at hu hx ha hv hy hb
  change u+x-a = v+y-b at e
  have hh := hj _ ha _ hb
  have hv' := congrArg pr e
  rw [map_sub,map_sub,map_add,map_add,hd _ hx,hd _ hy,h _ _ hh,add_zero,add_zero,sub_left_inj] at hv'
  have huv := he hu hv hv'
  subst v
  have he' := congrArg q e
  rw [map_sub,map_sub,map_add,map_add,hh,sub_left_inj,add_right_inj] at he'
  have hxy := hi hx hy he'
  subst y
  rw [sub_right_inj] at e
  rw [e]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Burst.fiber (c : Cloud P U X T K M) (b : Burst T M pr q N)
    (hJ : J ⊆ T) (hj : ∀ x ∈ J, ∀ y ∈ J, q x = q y) :
    ((T.image pr).card:ℝ)*N*J.card ≤ M^40*T.card := by
  obtain ⟨φ,hφ,D,hd,hN,hx,hi⟩ := b.dirs
  obtain ⟨E,he,hh,hr⟩ := Additive.reps T pr
  have h₀ : (E ×ˢ D ×ˢ J).card ≤ (T + spanTwo T φ - T).card := by
    apply card_le_card_of_injOn (fun z => z.1+z.2.1-z.2.2)
    · intro z hz
      obtain ⟨u,s⟩ := mem_product.mp hz
      obtain ⟨v,w⟩ := mem_product.mp s
      exact sub_mem_sub (add_mem_add (he u) (hd v)) (hJ w)
    · simpa only [coe_product] using additive_inj b.ref hx hi hr hj
  rw [card_product,card_product,hh,← mul_assoc] at h₀
  apply le_trans _ (c.growth hφ)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast h₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Burst.points (c : Cloud P U X T K M) (b : Burst T M pr q N)
    (hN : 0 ≤ N) (x : ℂ) :
    ((U.image (pr ∘ X)).card:ℝ) * freq U (q ∘ X) (q (X x)) * N ≤ M^41*P.card := by
  let J := T.filter fun z => q z = q (X x)
  have hh := b.fiber c (show J ⊆ T from filter_subset ..)
    fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  let D := U.filter fun y => (q ∘ X) y = q (X x)
  have hs : D.image X ⊆ J := by
    apply image_subset_iff.mpr
    intro y hy
    exact mem_filter.mpr ⟨c.cover (mem_image_of_mem _ (mem_filter.mp hy).1),(mem_filter.mp hy).2⟩
  have h₁ := c.condense (show D ⊆ U from filter_subset ..) hs
  have ht : (0:ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr c.nonempty)
  have hm : 0 < M := by linarith [c.large]
  have h₂ : U.image (pr ∘ X) ⊆ T.image pr := by rw [← image_image]; exact image_mono _ c.cover
  change _ * (D.card:ℝ) * N ≤ _
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card h₂)) (Nat.cast_nonneg _)) hN)
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ M*P.card),
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (T.image pr).card*N)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Burst.window (c : Cloud P U X T K M) (b : Burst T M pr q (N^2))
    (hN : 0 < N) (hH : 2*K*N ≤ H) :
    TestWindow P U H (M^21/N) X pr q := by
  have hm : 1 ≤ M := by linarith [c.large]
  have hk : 0 ≤ K := (Nat.cast_nonneg _).trans c.size
  have hp : 0 ≤ H := (by positivity : 0 ≤ 2*K*N).trans hH
  constructor
  · have h₁ : ((U.image (pr ∘ X)).card:ℝ) ≤ K := by
      rw [← image_image]
      exact (Nat.cast_le.mpr (card_image_le.trans (card_le_card c.cover))).trans c.size
    rw [div_mul_eq_mul_div,le_div_iff₀ hN]
    exact le_trans (by gcongr : _ ≤ 2*K*N) (hH.trans (le_mul_of_one_le_left hp (one_le_pow₀ hm)))
  · intro x hx
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),← pow_mul]
    apply (b.points c (sq_nonneg _) x).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by decide)) (Nat.cast_nonneg _)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q : ℝ}

variable [AddCommGroup ι] [AddCommGroup κ] {X Y : ℂ → ι} {T : Finset ι} {M N : ℝ}
    {pr q : ι →+ κ} {φ : Motion → ι ≃+ ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Good.trivial (r : Regular P C H) (a : Good P H A) :
    (A.card:ℝ) ≤ 128*scale P C := by
  simpa using cost_first r a (δ:=1) (by
    rw [one_pow]
    exact a.full_cost r a.sides.left_mem) zero_le_one

structure Permitted (G : Finset Motion) (φ : Motion → ι ≃+ ι)
    (pr q : ι →+ κ) : Prop where
  parent : ∀ g ∈ G, keeps (φ g) pr
  child : ∀ g ∈ G, keeps (φ g) q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Permitted.mono (h : Permitted G φ pr q) {D} (hd : D ⊆ G) : Permitted D φ pr q :=
  ⟨fun _ hx => h.parent _ (hd hx),fun _ hx => h.child _ (hd hx)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sameDigit (A : Finset Comparison) (φ : Motion → ι ≃+ ι) (pr q : ι →+ κ) :=
  ∀ z ∈ A, ∀ w ∈ A, agrees pr q (φ (ofPair z)) (φ (ofPair w))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem TestWindow.both (r : Regular P C H) (a : Good P H A)
    (w : TestWindow P U H δ X pr q)
    (hu : U ⊆ P) (hf : ∀ z ∈ A, z.1 ∈ U ×ˢ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : Permitted (A.image ofPair) φ pr q)
    (ha : sameDigit A φ pr q) (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1) :
    (A.card:ℝ) ≤ 128*δ*scale P C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
  · have := scale_nn P r.pos
    simp only [card_empty,Nat.cast_zero]; positivity
  have he : ∀ g ∈ A.image ofPair, agrees pr q (φ g) (φ (ofPair y)) := by
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact ha _ hz _ hy
  have hs := hk.child _ (mem_image_of_mem ofPair hy)
  apply cost_both r a _ _ hd
  · exact w.cost (f:=left) r a hu Subset.rfl (fun _ hz => mem_product.mpr
      ⟨(mem_product.mp (hf _ hz)).1,(a.sides.inside _ hz).2⟩) h hs hk.parent he hd hd'
  · exact w.cost (f:=right) r a hu Subset.rfl (fun _ hz => mem_product.mpr
      ⟨(mem_product.mp (hf _ hz)).2,(mem_offDiag.mp (mem_comparisons.mp (a.all hz)).2.1).2.1⟩)
      h hs hk.parent he hd hd'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Burst.cost (r : Regular P C H) (a : Good P H A)
    (c : Cloud P U X T K M) (hf : ∀ z ∈ A, z.1 ∈ U ×ˢ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : Permitted (A.image ofPair) φ pr q)
    (b : Burst T M pr q (N^2)) (hN : 0 < N) (hH : 2*K*N ≤ H)
    (ha : sameDigit A φ pr q) :
    (A.card:ℝ)*N ≤ 256*M^21*scale P C := by
  have hs := scale_nn P r.pos
  have hm : 0 < M := by linarith [c.large]
  by_cases hd : 2*(M^21/N) ≤ 1
  · have he := (b.window c hN hH).both r a c.sub hf h hk ha (by positivity) hd
    rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hN] at he
    linarith only [he,show 0 ≤ M^21*scale P C by positivity]
  · rw [← mul_div_assoc,div_le_iff₀ hN,one_mul] at hd
    exact (mul_le_mul (a.trivial r) (le_of_not_ge hd) hN.le (by positivity)).trans_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Burst.fraction (r : Regular P C H) (a : Good P H A)
    (c : Cloud P U X T K M) (hf : ∀ z ∈ A, z.1 ∈ U ×ˢ U)
    (h : transports (A.image ofPair) U P X Y φ)
    (hk : Permitted (A.image ofPair) φ pr q)
    (b : Burst T M pr q (N^2)) (hN : 0 < N) (hH : 2*K*N ≤ H)
    (ha : sameDigit A φ pr q) :
    (A.card:ℝ) ≤ 256*M^21*scale P C/N :=
  (le_div_iff₀ hN).mpr (b.cost r a c hf h hk hN hH ha)

end Erdos89.Local

end
end
