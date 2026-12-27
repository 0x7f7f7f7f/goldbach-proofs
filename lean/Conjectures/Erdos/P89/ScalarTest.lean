import Mathlib
import Conjectures.Erdos.P89.DepthSelection

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- ScalarTest -/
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

open Additive

structure Reserves (K Z B M : ℝ) (k m : ℕ) : Prop extends Room K Z B where
  extra : Z^5000 ≤ M
  head : M ≤ exp k
  start : 0 < k
  span : 3*k ≤ m
  spanLarge : M^50 ≤ (2:ℝ)^m
  spanSmall : (2:ℝ)^m ≤ B
  slack : exp (binaryLoss m + k) ≤ B

variable {k m : ℕ} {M N : ℝ}
    {X : ℂ → ι} [AddCommGroup ι] {T E : Finset ι} {U' V' : Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reserves.zle (h : Reserves K Z B M k m) {i : ℕ} (hi : i ≤ 5000) : Z^i ≤ M :=
  (pow_le_pow_right₀ (by linarith [h.base] : 1 ≤ Z) hi).trans h.extra

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reserves.medium (h : Reserves K Z B M k m) : Z ≤ M := by
  simpa using h.zle (i:=1) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reserves.huge (h : Reserves K Z B M k m) : 1024 ≤ M := h.base.trans h.medium

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reserves.mpos (h : Reserves K Z B M k m) : 0 < M := h.zpos.trans_le h.medium

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reserves.admits (h : Reserves K Z B M k m) {i : ℕ} (hi : i ≤ 50) : M^i ≤ B :=
  (pow_le_pow_right₀ (by linarith [h.huge] : 1 ≤ M) hi).trans (h.spanLarge.trans h.spanSmall)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reserves.cutoff (a : Bed P U V I F C H K Q Z)
    (h : Reserves K Z B M k m) (hn : N ≤ B) : 2*K*N ≤ H := by
  have ht := h.kpos
  have hp := h.bpos
  have hh : 2*B ≤ K := by
    apply le_trans _ (h.out (show 2 ≤ 512 by decide))
    nlinarith [h.ble]
  linarith only [a.room,mul_le_mul_of_nonneg_right hn ht.le,mul_le_mul_of_nonneg_left hh ht.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reserves.pos (h : Reserves K Z B M k m) : 1 ≤ m := by
  have := h.span
  have := h.start
  omega

structure Chosen (P U V U' V' : Finset ℂ) (K Z M B H : ℝ) (k m : ℕ)
    (X : ℂ → ι) (T E : Finset ι) (R : ℝ) : Prop where
  sub₁ : U' ⊆ U
  sub₂ : V' ⊆ V
  large₁ : U.card ≤ 4*U'.card
  large₂ : V.card ≤ 4*V'.card
  whole : T = (U' ∪ V').image X
  bound : Range P H R (Z^16)
  patch : Patch P U' V' R (Z^16) X T
  scale : Reserves K Z B M k m
  cloud : Cloud P (U' ∪ V') X T K M
  small : Small T k
  subset : E ⊆ T
  loss : (T.card:ℝ) ≤ exp (binaryLoss m)*E.card
  long : steps T (halo T) E (tolerance m) m

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bed.choose_labels (a : Bed P U V I F C H K Q Z)
    (h : Reserves K Z B M k m)
    (hb : compatible P H (U ×ˢ V) X I F)
    (h₀ : ∃ D ⊆ U, 4*(U \ D).card ≤ U.card ∧ ((D.image X).card:ℝ) ≤ N)
    (hn : 0 ≤ N) (hs : B*N ≤ K) :
    ∃ U' V' T E R, Chosen P U V U' V' K Z M B H k m X T E R := by
  obtain ⟨U',hu,V',hv,R,hl,hr,he,hR,hP⟩ := a.patch h.toRoom hb h₀ hn hs
  let T := (U' ∪ V').image X
  have c := hP.cloud h.toRoom hR hn hs he
  have hd : Cloud P (U' ∪ V') X T K M := ⟨c.large.trans h.extra,c.nonempty,c.size,c.sub,c.cover,
    c.diff.trans (mul_le_mul_of_nonneg_right h.extra (Nat.cast_nonneg _)),
    fun _ hi => (c.cap _ hi).trans (mul_le_mul_of_nonneg_right h.extra (Nat.cast_nonneg _))⟩
  have hh := hd.small h.start h.head
  obtain ⟨E,hE,hc,hs'⟩ := hh.local_steps h.span
  exact ⟨U',V',T,E,R,hu,hv,hl,hr,rfl,hR,hP,h,hd,hh,hE,hc,hs'⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Chosen.visible (c : Chosen P U V U' V' K Z M B H k m X T E R)
    (a : Bed P U V I F C H K Q Z) [AddCommGroup κ] (p : ι →+ κ)
    (hp : Most U Q 2 (depthRange P B (p ∘ X))) :
    ∃ d ∈ E-E, p d ≠ 0 := by
  have h := c.scale
  have hw := joint_wide a h.toRoom hp c.sub₁ c.large₁
  rw [← image_image] at hw
  have ht : U'.image X ⊆ T := by rw [c.whole]; exact image_mono X subset_union_left
  apply c.small.visible p c.subset c.loss
  exact (h.slack.trans_lt (lt_self_pow₀ (by linarith [h.ble] : 1 < B)
    (show 1 < (125:ℕ) by decide))).trans_le
      (hw.trans (Nat.cast_le.mpr (card_le_card (image_mono _ ht))))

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

variable [AddCommGroup ι] {p : ι →+ ι} {φ : ι ≃+ ι} {d : ι} {T E : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def drop (p : ι →+ ι) : ℕ → (ι →+ ι)
  | 0 => AddMonoidHom.id _
  | n+1 => p.comp (drop p n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem drop_zero (p : ι →+ ι) (x : ι) : drop p 0 x = x := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem drop_succ (p : ι →+ ι) (n : ℕ) (x : ι) :
    drop p (n+1) x = p (drop p n x) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem drop_add (p : ι →+ ι) (m n : ℕ) (x : ι) :
    drop p (m+n) x = drop p m (drop p n x) := by
  induction m with
  | zero => rw [zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,drop_succ,ih,drop_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem drop_vanish (h : drop p n d = 0) {m : ℕ} (hm : n ≤ m) :
    drop p m d = 0 := by
  rw [← Nat.sub_add_cancel hm,drop_add,h,map_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def commutes (p : ι →+ ι) (φ : ι ≃+ ι) := ∀ x, p (φ x) = φ (p x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem commutes.iter (h : commutes p φ) (j : ℕ) : commutes (drop p j) φ := by
  intro x
  induction j with
  | zero => rfl
  | succ j ih => rw [drop_succ,drop_succ,ih,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem commutes.keeps (h : commutes p φ) : keeps φ p := by
  intro x
  rw [h,map_eq_zero_iff φ φ.injective]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem commutes.digit (h : commutes p φ) {ψ : ι ≃+ ι} (h' : commutes p ψ)
    (ha : agrees p (AddMonoidHom.id _) φ ψ) (j : ℕ) :
    agrees (drop p (j+1)) (drop p j) φ ψ := by
  intro x hx
  rw [h.iter,h'.iter]
  exact ha _ hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem depth_vanish {X : ℕ → ℂ → ι} (step : ∀ i, p ∘ X (i+1) = X i)
    (x : ℂ) (h : X 0 x = 0) (j : ℕ) :
    drop p j (X j x) = 0 := by
  induction j with
  | zero => exact h
  | succ j ih =>
    have hh : p (X (j+1) x) = X j x := congrFun (step j) x
    rw [drop_add,show drop p 1 (X (j+1) x) = X j x from hh,ih]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem active_layer (p : ι →+ ι)
    (ht : ∀ x ∈ E, drop p n x = 0) (hv : ∃ d ∈ E-E, d ≠ 0) :
    ∃ j : ℕ, (∀ x ∈ E-E, drop p (j+1) x = 0) ∧ ∃ d ∈ E-E, drop p j d ≠ 0 := by
  let Q := fun j => ∃ d ∈ E-E, drop p j d ≠ 0
  have hh : Q 0 := hv
  let j := Nat.findGreatest Q n
  have hj : Q j := Nat.findGreatest_spec (Nat.zero_le _) hh
  refine ⟨j,?_,hj⟩
  intro x hx
  by_cases h : j+1 ≤ n
  · exact of_not_not fun h' =>
      Nat.findGreatest_is_greatest (Nat.lt_succ_self j) h ⟨x,hx,h'⟩
  · obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
    exact drop_vanish (n:=n) (by rw [map_sub,ht a ha,ht b hb,sub_self]) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def primeOrder (p : ι →+ ι) (l : ℕ) :=
  ∀ d, p d = 0 → d ≠ 0 → ∀ a b : ℕ, a < l → b < l → a • d = b • d → a = b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem digits_many {m l j : ℕ} (hp : primeOrder p l)
    (ht : drop p (j+1) d = 0) (hn : drop p j d ≠ 0) :
    let A := (range (min l (2^m))).image (fun i => i • d)
    A.card = min l (2^m) ∧ (∀ x ∈ A, drop p (j+1) x = 0) ∧ Set.InjOn (drop p j) (A:Set ι) := by
  have h₀ : ∀ a ∈ range (min l (2^m)), ∀ b ∈ range (min l (2^m)),
      drop p j (a • d) = drop p j (b • d) → a = b := by
    intro a ha b hb h
    rw [map_nsmul,map_nsmul] at h
    exact hp _ ht hn _ _ (lt_of_lt_of_le (mem_range.mp ha) (min_le_left _ _))
      (lt_of_lt_of_le (mem_range.mp hb) (min_le_left _ _)) h
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact (card_image_iff.mpr (fun _ ha _ hb e => h₀ _ ha _ hb (congrArg _ e))).trans (card_range _)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [map_nsmul,ht,smul_zero]
  · intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [h₀ a ha b hb he]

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

variable [AddCommGroup ι] {p : ι →+ ι} {X : ℕ → ℂ → ι}
    {m l k : ℕ} {T E : Finset ι} {U' V' : Finset ℂ} {M : ℝ}

structure ScalarData (P U V : Finset ℂ) (I : Finset α) (F : α → Finset Segment)
    (H B : ℝ) (X : ℕ → ℂ → ι) (p : ι →+ ι) : Prop where
  step : ∀ j, p ∘ X (j+1) = X j
  deep : ∀ᶠ j : ℕ in Filter.atTop, Set.InjOn (X j) (P : Set ℂ)
  base : ∀ x ∈ U ∪ V, X 0 x = 0
  first : ((U.image (X 1)).card:ℝ) ≤ B
  affine : ∀ j, compatible P H (U ×ˢ V) (X j) I F
  action : ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ U ×ˢ V) →
    (∀ z ∈ A, z.2 ∈ F i) → ∃ (Y : ℕ → ℂ → ι) (φ : Motion → ι ≃+ ι) (tag : Motion → ι → ι),
      Link A (X 1) (Y 1) ∧ determined A (X 1) (Y 1) tag ∧
      (∀ j, transports (A.image ofPair) (U ∪ V) P (X j) (Y j) φ) ∧
      (∀ g ∈ A.image ofPair, commutes p (φ g)) ∧
      ∀ z ∈ A, ∀ w ∈ A, tag (ofPair z) = tag (ofPair w) →
        agrees p (AddMonoidHom.id ι) (φ (ofPair z)) (φ (ofPair w))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ScalarData.ladder (s : ScalarData P U V I F H B X p) :
    Ladder P U V I F H B X p := by
  refine ⟨s.step,s.first,s.deep,fun j => (s.affine j).aligned,?_⟩
  intro i hi A a hs ht m
  obtain ⟨Y,φ,t,h₁,h₂,h₃,h₄,h₅⟩ := s.action _ hi _ a hs ht
  exact ⟨Y 1,Y (m+1),φ,t,h₁,h₂,(h₃ _).mono Subset.rfl subset_union_left Subset.rfl,
    fun _ hg => (h₄ _ hg).keeps,h₅⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ScalarData.extract (a : Bed P U V I F C H K Q Z) (h : Reserves K Z B M k m)
    (s : ScalarData P U V I F H B X p) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ U' V' T E R,
      Chosen P U V U' V' K Z M B H k m (X j) T E R ∧ ∃ d ∈ E-E, d ≠ 0 := by
  obtain ⟨j,hj,he⟩ := s.ladder.depth a h.toRoom
  let D := U.filter (depthRange P B (X j))
  have h₀ : 4*(U \ D).card ≤ U.card := by
    have hh := he (U \ D) sdiff_subset fun _ hx hp =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hp⟩)
    suffices (4:ℝ)*(U \ D).card ≤ U.card by exact_mod_cast this
    linarith only [hh,mul_le_mul_of_nonneg_right a.broad (Nat.cast_nonneg (α:=ℝ) (U \ D).card),
      Nat.cast_nonneg (α:=ℝ) (U \ D).card]
  have hp := h.bpos
  have hh : ((D.image (X j)).card:ℝ) ≤ B^257 := by
    apply supported_card (f:=X j) a.npos le_rfl (by positivity)
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hx).2.1
  have hs : B*B^257 ≤ K := by rw [← pow_succ']; exact h.out (by decide)
  obtain ⟨U',V',T,E,R,c⟩ := a.choose_labels h (s.affine j) ⟨D,filter_subset ..,h₀,hh⟩
    (by positivity) hs
  exact ⟨_,hj,U',V',T,E,R,c,c.visible a (AddMonoidHom.id ι) he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ScalarData.burst (h : Reserves K Z B M k m)
    (s : ScalarData P U V I F H B X p)
    (c : Chosen P U V U' V' K Z M B H k m (X n) T E R) (hv : ∃ d ∈ E-E, d ≠ 0)
    (hp : primeOrder p l) (hl : M^50 ≤ l) :
    ∃ j, Burst T M (drop p (j+1)) (drop p j) ((M^25)^2) := by
  have ht : ∀ x ∈ E, drop p n x = 0 := by
    intro x hx
    have hh := c.subset hx
    rw [c.whole] at hh
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hh
    exact depth_vanish s.step u (s.base _ (union_subset_union c.sub₁ c.sub₂ hu)) n
  obtain ⟨j,hj,d,hd,he⟩ := active_layer p ht hv
  obtain ⟨h₁,h₂,h₃⟩ := digits_many (m:=m) hp (hj d hd) he
  refine ⟨j,⟨?_,AddEquiv.refl ι,c.cloud.mixed_one,_,?_,?_,h₂,h₃⟩⟩
  · intro x y h
    rw [drop_succ,drop_succ,h]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact block.subset c.small.nonempty _ (c.long.single c.small.nonempty h.pos hd i
      (lt_of_lt_of_le (mem_range.mp hi) (min_le_right _ _)))
  · rw [h₁,Nat.cast_min,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
    exact le_min hl h.spanLarge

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

variable [AddCommGroup ι] {p : ι →+ ι} {X : ℕ → ℂ → ι}
    {m l k : ℕ} {T E : Finset ι} {U' V' : Finset ℂ} {M N : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reserves.tag_room (a : Bed P U V I F C H K Q Z)
    (h : Reserves K Z B M k m) (hn : N ≤ K) :
    2*N*Z^6 ≤ H := by
  have ht := h.bpos
  have hm : 0 < K := h.kpos
  have he : 2*Z^6 ≤ K := by
    apply le_trans _ h.top
    apply le_trans _ (h.pow (show (7:ℕ) ≤ 1000 by decide))
    rw [pow_succ' Z 6]
    exact mul_le_mul_of_nonneg_right (by linarith [h.base]) (pow_nonneg h.zpos.le _)
  linarith only [a.room,mul_le_mul_of_nonneg_left he hm.le,mul_le_mul_of_nonneg_right hn
    (pow_nonneg h.zpos.le 6)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Reserves.scalar_cost (h : Reserves K Z B M k m) (hs : 0 ≤ s) :
    (Z*Z^8)^4 * (256*M^21*s/M^25) + 192*Z⁻¹*s ≤ 1024*Z⁻¹*s := by
  have hp := h.mpos
  have hz := h.zpos
  have hm : 1 ≤ M := by linarith [h.huge]
  have ht : (Z*Z^8)^4 * M^21*Z ≤ M^25 := by
    rw [← pow_succ',← pow_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (h.zle (by decide)) (by positivity))
      h.medium hz.le (by positivity)).trans ((by ring : M*M^21*M = M^23).le.trans
        (pow_le_pow_right₀ hm (by decide)))
  have he : (Z*Z^8)^4 * (256*M^21*s/M^25) ≤ 256*Z⁻¹*s := by
    rw [← mul_div_assoc,← div_eq_mul_inv,div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) hz]
    linarith only [mul_le_mul_of_nonneg_right ht hs]
  linarith only [he,mul_nonneg (inv_nonneg.mpr hz.le) hs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ScalarData.characteristic (a : Bed P U V I F C H K Q Z) (h : Reserves K Z B M k m)
    (s : ScalarData P U V I F H B X p) (hp : primeOrder p l)
    (hx : ∀ x ∈ U, ∀ y ∈ U, X 1 x = X 1 y) :
    (l:ℝ) < M^50 := by
  by_contra! hl
  obtain ⟨n,hn,U',V',T,E,R,c,hv⟩ := s.extract a h
  obtain ⟨j,b⟩ := s.burst h c hv hp hl
  have hm := h.mpos
  have hz := h.zpos
  have he := scale_nn P a.pos
  obtain ⟨i,hi,A,ha,hs,ht,hA⟩ := a.fire h.toRoom c.sub₁ c.sub₂
    (by have := c.large₁; omega) (by have := c.large₂; omega)
  obtain ⟨Y,φ,t,h₁,h₂,h₃,h₄,h₅⟩ := s.action _ hi _ ha
    (fun _ hx => product_subset_product c.sub₁ c.sub₂ (hs _ hx)) ht
  have hh : ∀ z ∈ A, weighty P (X 1) Z z.1.1 := by
    intro z hz'
    have hu := c.sub₁ (mem_product.mp (hs _ hz')).1
    have hl : U ⊆ P.filter fun x => X 1 x = X 1 z.1.1 := fun x hx' =>
      mem_filter.mpr ⟨a.side₁ hx',hx x hx' _ hu⟩
    unfold weighty loads freq
    rw [mul_comm]
    exact le_trans (by linarith [a.big₁,a.npos] : (P.card:ℝ) ≤ Z*U.card)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hl)) hz.le)
  apply hA.not_ge
  apply le_trans _ (h.scalar_cost he)
  apply tag_cost a.toRegular ha h₁ h₂ (by linarith [a.base]) hz.le
    (h.tag_room a (h.ge.trans h.top)) hh (by positivity)
  intro D hd he'
  have hg := image_mono ofPair hd
  have hk (g) (h' : g ∈ D.image ofPair) := h₄ g (hg h')
  have ht' : Permitted (D.image ofPair) φ (drop p (j+1)) (drop p j) :=
    ⟨fun _ hx => ((hk _ hx).iter _).keeps,fun _ hx => ((hk _ hx).iter _).keeps⟩
  have hs' : ∀ z ∈ D, z.1 ∈ (U' ∪ V') ×ˢ (U' ∪ V') :=
    fun _ hx => product_subset_product subset_union_left subset_union_right (hs _ (hd hx))
  exact b.fraction a.toRegular (ha.direct.mono hd) c.cloud hs'
    ((h₃ n).mono hg (union_subset_union c.sub₁ c.sub₂) Subset.rfl) ht'
    (by positivity) (h.cutoff a (h.admits (by decide)))
    (fun z hz w hw => (hk _ (mem_image_of_mem _ hz)).digit (hk _ (mem_image_of_mem _ hw))
      (h₅ _ (hd hz) _ (hd hw) (he' _ hz _ hw)) _)

end Erdos89.Local

end
end


/- MixedMotions -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem set_overlap {I : Finset ι} {J : Finset κ} {F : ι → Finset κ}
    (h : ∀ i ∈ I, F i ⊆ J) :
    (∑ i ∈ I, ((F i).card:ℝ))^2 ≤
      J.card * ∑ i ∈ I, ∑ j ∈ I, ((F i ∩ F j).card:ℝ) := by
  let d (k : κ) : ℝ := ∑ i ∈ I, if k ∈ F i then 1 else 0
  have hc (D : Finset κ) (hD : D ⊆ J) :
      (D.card:ℝ) = ∑ k ∈ J, if k ∈ D then (1:ℝ) else 0 := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hD]
  have h₁ : ∑ i ∈ I, ((F i).card:ℝ) = ∑ k ∈ J, d k := by
    unfold d
    rw [sum_comm (s:=J)]
    exact sum_congr rfl fun i hi => hc _ (h i hi)
  have h₂ : ∑ i ∈ I, ∑ j ∈ I, ((F i ∩ F j).card:ℝ) = ∑ k ∈ J, d k^2 := by
    simp only [d,sq,sum_mul_sum]
    rw [sum_comm (s:=J)]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm (s:=J)]
    apply sum_congr rfl
    intro j _
    rw [hc _ (inter_subset_left.trans (h _ hi))]
    simp [ite_and,inter_comm,inter_assoc,inter_left_comm]
  rw [h₁,h₂]
  have hs := sum_mul_sq_le_sq_mul_sq J d (fun _ => (1:ℝ))
  simpa [mul_comm] using hs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem many_overlap {I : Finset ι} {J : Finset κ} {F : ι → Finset κ}
    (h : ∀ i ∈ I, F i ⊆ J) (hi : I.Nonempty)
    (hr : 0 < R) (hb : 2 ≤ B)
    (h₁ : ∀ i ∈ I, R ≤ B * (F i).card)
    (h₂ : (J.card:ℝ) ≤ B * R) :
    ∃ i ∈ I, ∃ D ⊆ I, (I.card:ℝ) ≤ B^5*D.card ∧
      ∀ j ∈ D, R ≤ B^4*(F i ∩ F j).card := by
  let v (i j : ι) : ℝ := (F i ∩ F j).card
  let W i := ∑ j ∈ I, v i j
  obtain ⟨i,hi',he⟩ := I.exists_max_image W hi
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hi)
  have hb' : 0 < B := by linarith
  have h₃ : (I.card:ℝ)*R ≤ B^3 * W i := by
    have hh := sum_le_sum h₁
    rw [sum_const,nsmul_eq_mul,← mul_sum] at hh
    have hv := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow B] at hv
    have h₄ := sum_le_card_nsmul I W _ he
    rw [nsmul_eq_mul] at h₄
    have h₅ : (∑ j ∈ I, ((F j).card:ℝ))^2 ≤
        B*R*(I.card * W i) :=
      (set_overlap h).trans (mul_le_mul h₂ h₄
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
    apply le_of_mul_le_mul_left _ (mul_pos hp hr)
    linarith only [hv,mul_le_mul_of_nonneg_left h₅ (sq_nonneg B)]
  let D := I.filter fun j => R ≤ B^4*v i j
  refine ⟨i,hi',D,filter_subset ..,?_,fun _ hj => (mem_filter.mp hj).2⟩
  have h₄ : B^4*W i ≤ (I.card:ℝ)*R + D.card*(B^5*R) := by
    unfold W
    rw [mul_sum,← nsmul_eq_mul,← sum_const,← nsmul_eq_mul,← sum_const]
    unfold D
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    split
    · have hv : v i j ≤ B*R :=
        (Nat.cast_le.mpr (card_le_card (inter_subset_right.trans (h _ hj)))).trans h₂
      linarith only [hr,mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ B^4)]
    · rw [add_zero]
      exact le_of_not_ge (by assumption)
  apply le_of_mul_le_mul_right _ hr
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ hb'.le,
    mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ I.card*R)]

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

variable [AddCommGroup ι] {T J : Finset ι} {X Y : ℂ → ι} {M : ℝ} {φ ψ : ι ≃+ ι}
    {x y : ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def translated (T : Finset ι) (φ : ι ≃+ ι) (x : ι) := T.image (fun t => φ t + x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem translated_self (h : J ⊆ translated T φ x) :
    (translated T φ x - J).card ≤ (T-T).card := by
  have hs : translated T φ x - J ⊆ (T-T).image φ := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
    obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_image.mp (h hb)
    exact mem_image.mpr ⟨_,sub_mem_sub ha' hb',by rw [map_sub,add_sub_add_right_eq_sub]⟩
  exact (card_le_card hs).trans card_image_le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def relative (φ ψ : ι ≃+ ι) := ψ.trans φ.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem translated_pair (φ ψ : ι ≃+ ι) (x y : ι) :
    (T-T.image (relative φ ψ)).card ≤ (translated T φ x - translated T ψ y).card := by
  apply card_le_card_of_injOn (fun z => φ z + (x-y))
  · intro t ht
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp ht
    obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
    refine mem_sub.mpr ⟨_,mem_image_of_mem (fun t => φ t+x) ha,
      _,mem_image_of_mem (fun t => ψ t+y) hb',?_⟩
    simp only [relative,AddEquiv.trans_apply,map_sub,AddEquiv.apply_symm_apply]
    abel
  · exact fun _ _ _ _ e => φ.injective (add_right_cancel e)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem mixed_of_overlap (hT : T.Nonempty) (hm : 0 ≤ M)
    (hd : ((T-T).card:ℝ) ≤ M*T.card)
    (hx : J ⊆ translated T φ x) (hy : J ⊆ translated T ψ y)
    (hs : (T.card:ℝ) ≤ M*J.card) :
    Mixed T M (relative φ ψ) := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  have h₁ := (Nat.mul_le_mul_right J.card (translated_pair (T:=T) φ ψ x y)).trans
    ((ruzsa_triangle_inequality_sub_sub_sub _ _ _).trans
      (Nat.mul_le_mul (translated_self hx) (translated_self hy)))
  have h₂ : ((T-T.image (relative φ ψ)).card:ℝ) * J.card ≤ ((T-T).card:ℝ)^2 := by
    rw [sq]; exact_mod_cast h₁
  have h₃ := h₂.trans (pow_le_pow_left₀ (by positivity) hd 2)
  unfold Mixed
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ)
    (T-T.image (relative φ ψ)).card),mul_le_mul_of_nonneg_left h₃ hm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def markedY (A : Finset Comparison) (Y : ℂ → ι) (g : Motion) :=
  (groupAt A g).image fun z => Y z.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem aligned.cardY (b : aligned A X Y) (g : Motion) :
    (marked A (table X Y) g).card ≤ (markedY A Y g).card := by
  apply card_le_card_of_injOn _ _ (b.table_inj g).2
  intro i hi
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
  exact mem_image_of_mem (fun z => Y z.2.1) hz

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

variable [AddCommGroup ι] {T : Finset ι} {X Y : ℂ → ι} {M : ℝ} {φ : Motion → ι ≃+ ι}
    {D : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem transports.on_source (a : Good P H A) (hs : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ)
    {z w} (hz : z ∈ A) (hw : w ∈ A) (he : ofPair z = ofPair w) :
    Y z.2.1 - Y w.2.1 = φ (ofPair z) (X z.1.1 - X w.1.1) := by
  have h₀ := h _ (mem_image_of_mem _ hz) _ (hs _ hz) (by rw [first]; exact (a.sides.inside _ hz).2)
    _ (hs _ hw) (by rw [he,first]; exact (a.sides.inside _ hw).2)
  rwa [first,he,first,← he] at h₀

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem transports.aligned (a : Good P H A) (hs : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ) : Local.aligned A X Y := by
  intro z hz w hw he
  rw [← sub_eq_zero (a:=Y _), h.on_source a hs hz hw he,map_eq_zero_iff _ (φ _).injective,
    sub_eq_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def offset (X Y : ℂ → ι) (φ : Motion → ι ≃+ ι) (z : Comparison) :=
  Y z.2.1 - φ (ofPair z) (X z.1.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem transports.inside (a : Good P H A) (hs : ∀ z ∈ A, z.1.1 ∈ U)
    (h : transports (A.image ofPair) U P X Y φ) (hu : U.image X ⊆ T)
    (hd : D ⊆ A) (hz : z ∈ A) :
    markedY D Y (ofPair z) ⊆ translated T (φ (ofPair z)) (offset X Y φ z) := by
  intro i hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  obtain ⟨hw',he⟩ := mem_filter.mp hw
  have hx := h.on_source a hs hz (hd hw') he.symm
  rw [map_sub] at hx
  exact mem_image.mpr ⟨_,hu (mem_image_of_mem _ (hs _ (hd hw'))),
    by unfold offset; linear_combination (norm:=abel) hx⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Range.samples (r : Regular P C H) (a : Good P H A)
    (h : Range P H R Z)
    (hb : ∀ z ∈ A, balanced R Z P.card (loads P X z.1.1))
    (b : aligned A X Y) :
    ∃ D ⊆ A, ∃ F ⊆ D, (A.card:ℝ) ≤ F.card + 128*Z⁻¹*scale P C ∧
      (∀ z ∈ F, R ≤ Z^5*(markedY D Y (ofPair z)).card) ∧
      (∀ g, markedY D Y g ⊆ occupied P Y (R*Z^5)) := by
  have hz := h.zpos
  obtain ⟨D,hD,h₀,h₁⟩ := trim_fit r a a.sides b h.base (fun _ hx => h.alloc (hb _ hx))
  obtain ⟨F,hF,h₂,h₃⟩ := h.dense r (a.mono hD) (a.sides.mono hD) (b.mono hD)
    (fun _ hx => hb _ (hD hx))
  refine ⟨_,hD,_,hF,by linarith only [h₁,h₃],?_,?_⟩
  · intro z hz'
    rw [mul_comm]
    exact (h₂ z hz').trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((b.mono hD).cardY _))
      (by positivity))
  · intro g i hi
    obtain ⟨z,hx,rfl⟩ := mem_image.mp hi
    have hh := (mem_filter.mp hx).1
    have ht : weighty P Y (R*Z^5) z.2.1 := (h.transfer (hb _ (hD hh)) (h₀ _ hh)).1
    exact ht.mem (a.sides.inside _ (hD hh)).2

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

variable {U' V' : Finset ℂ} {M N : ℝ} {m k : ℕ} [AddCommGroup ι]
    {X Y : ℂ → ι} {T E : Finset ι} {φ : Motion → ι ≃+ ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Chosen.mixing (r : Regular P C H)
    (c : Chosen P U V U' V' K Z M B H k m X T E R)
    (a : Good P H A) (hc : threshold P C Z < A.card)
    (hs : ∀ z ∈ A, z.1.1 ∈ U' ∪ V')
    (h : transports (A.image ofPair) (U' ∪ V') P X Y φ) :
    ∃ z₀ ∈ A, ∃ D ⊆ A, Local.scale P C < M*D.card ∧
      ∀ z ∈ D, Mixed T M (relative (φ (ofPair z₀)) (φ (ofPair z))) := by
  have t := c.scale
  have hz := t.zpos
  have hz' : 1 ≤ Z := by linarith [t.base]
  have hh := c.bound.pos
  have he := scale_nn P r.pos
  have hb (z) (hz : z ∈ A) : balanced R (Z^16) P.card (loads P X z.1.1) :=
    c.patch.heavy _ (c.patch.used (mem_image_of_mem _ (hs _ hz)))
  obtain ⟨D,hD,J,hJ,h₁,h₂,h₃⟩ := c.bound.samples r a hb (h.aligned a hs)
  have hl : Local.scale P C < Z*J.card := by
    have hx : 128*(Z^16)⁻¹*Local.scale P C ≤ 128*Z⁻¹*Local.scale P C := by
      gcongr
      exact le_self_pow₀ hz' (show (16:ℕ) ≠ 0 by decide)
    unfold threshold at hc
    apply lt_of_mul_lt_mul_left (a:=Z⁻¹) _ (by positivity)
    rw [← mul_assoc,inv_mul_cancel₀ hz.ne',one_mul]
    linarith only [h₁,hx,hc,mul_nonneg (inv_nonneg.mpr hz.le) he]
  have hj : J.Nonempty := card_pos.mp (Nat.cast_pos.mp (pos_of_mul_pos_right (he.trans_lt hl) hz.le))
  obtain ⟨z,hz₀,W,hW,hw,hq⟩ := many_overlap
    (F:=fun z => markedY D Y (ofPair z)) (I:=J)
    (fun _ _ => h₃ _) hj hh (by
      have := c.bound.base
      exact le_trans this (le_self_pow₀ (by linarith) (by decide : (5:ℕ) ≠ 0)))
    h₂ (by
      rw [mul_comm]
      exact occupied_card r.nonempty Y (by positivity))
  have hd := hJ.trans hD
  refine ⟨z,hd hz₀,W,hW.trans hd,hl.trans_le ?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left hw hz.le).trans
    rw [← mul_assoc,← pow_mul,← pow_mul,← pow_succ']
    exact mul_le_mul_of_nonneg_right (t.zle (by decide)) (Nat.cast_nonneg _)
  · intro w h'
    have hh' := hq w h'
    have h₄ := h.inside a hs c.patch.used hD (hd hz₀)
    have h₅ := h.inside a hs c.patch.used hD (hd (hW h'))
    apply mixed_of_overlap c.cloud.nonempty t.mpos.le c.cloud.diff
      (inter_subset_left.trans h₄) (inter_subset_right.trans h₅)
    apply c.patch.upper.trans
    rw [mul_comm R]
    apply (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ (Z^16)^2)).trans
    rw [← mul_assoc,← pow_mul,← pow_mul,← pow_mul,← pow_add]
    exact mul_le_mul_of_nonneg_right (t.zle (by decide)) (Nat.cast_nonneg _)

end Erdos89.Local

end
end


/- ZeroPattern -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable [AddCommGroup ι] [AddCommGroup κ] {T : Finset ι} {M K : ℝ} {X : ℂ → ι}
    {φ : ι ≃+ ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ties (T : Finset ι) (f : ι → κ) := (T ×ˢ T).filter fun p => f p.1 = f p.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Cloud.ties (c : Cloud P U X T K M) (p : ι →+ κ) :
    ((Local.ties T p).card:ℝ)*(T.image p).card ≤ M*(T.card:ℝ)^2 := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr (c.nonempty.image p))
  have hm : 0 < M := by linarith [c.large]
  rw [mul_comm M,sq,mul_assoc,← le_div_iff₀ hp,mul_div_assoc]
  apply Spatial.count_by (f:=Prod.fst) (I:=T) _ le_rfl (by positivity)
  · intro E he hh
    rw [le_div_iff₀ hp,mul_comm (E.card:ℝ),mul_comm (T.card:ℝ)]
    apply le_trans _ c.diff
    have h₀ : E.image Prod.snd ⊆ T :=
      image_subset_iff.mpr fun _ hx => (mem_product.mp (mem_filter.mp (he hx)).1).2
    have h₁ : Set.InjOn Prod.snd (E:Set (ι × ι)) :=
      fun _ hx _ hy e => Prod.ext (hh _ hx _ hy) e
    have h₂ : ∀ a ∈ E.image Prod.snd, ∀ b ∈ E.image Prod.snd, p a = p b := by
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      rw [← (mem_filter.mp (he hx)).2,← (mem_filter.mp (he hy)).2,hh _ hx _ hy]
    rw [← card_image_of_injOn h₁,← Nat.cast_mul]
    exact Nat.cast_le.mpr ((Additive.diff_fiber p h₂).trans
      (card_le_card (sub_subset_sub Subset.rfl h₀)))
  · exact fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Cloud.project (c : Cloud P U X T K M) (h : Mixed T M φ)
    (p : ι →+ κ) :
    (((T-T.image φ).image p).card:ℝ) ≤ M^40*(T.image p).card := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.nonempty)
  have hm : 0 < M := by linarith [c.large]
  obtain ⟨J,hj,h₀,h₁⟩ := Additive.pool p (c.nonempty.image p)
    (D:=T) (fun _ hx => mem_image_of_mem _ hx)
  have h₂ := Additive.diff_fiber (A:=T-T.image φ) p h₁
  obtain ⟨x,hx⟩ := c.nonempty
  have hh : ((T-T.image φ)-J).card ≤ (T + spanTwo T φ - T).card := by
    apply card_le_card_of_injOn (fun z => z + φ x)
    · intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
      obtain ⟨u,hu,s,hs,rfl⟩ := mem_sub.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
      have he : 0 ∈ block T := mem_sub.mpr ⟨_,add_mem_add hx hx,_,add_mem_add hx hx,sub_self _⟩
      have hf : x-v ∈ block T := mem_sub.mpr ⟨_,add_mem_add hx hx,_,add_mem_add hv hx, add_sub_add_right_eq_sub ..⟩
      exact mem_sub.mpr ⟨_,add_mem_add hu (add_mem_add he (mem_image_of_mem φ hf)),
        b,hj hb,by rw [map_sub]; abel⟩
    · exact fun _ _ _ _ e => add_right_cancel e
  have h₃ : (((T-T.image φ).image p).card:ℝ)*J.card ≤ M^40*T.card := by
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr (h₂.trans hh)).trans (c.growth h)
  have h₄ : (T.card:ℝ) ≤ J.card*(T.image p).card := by exact_mod_cast h₀
  apply le_of_mul_le_mul_right _ ht
  linarith only [mul_le_mul_of_nonneg_right h₄
    (Nat.cast_nonneg (α:=ℝ) ((T-T.image φ).image p).card),
    mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α:=ℝ) (T.image p).card)]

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

variable [AddCommGroup ι] [AddCommGroup κ] {T : Finset ι} {M : ℝ}
    {S : Finset α} {φ : α → ι ≃+ ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tuples (S : Finset α) (T : Finset ι) (p : ι →+ κ) (φ : α → ι ≃+ ι) :=
  (S ×ˢ (T ×ˢ T) ×ˢ T ×ˢ T).filter fun x =>
    p (x.2.1.1-φ x.1 x.2.2.1) = p (x.2.1.2-φ x.1 x.2.2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tuples_min (p : ι →+ κ) (hm : 0 ≤ M)
    (h : ∀ s ∈ S, (((T-T.image (φ s)).image p).card:ℝ) ≤ M) :
    (S.card:ℝ)*T.card^4 ≤ M*(tuples S T p φ).card := by
  rw [card_eq_sum_card_fiberwise (s:=tuples S T p φ) (f:=Prod.fst) (t:=S)
    (fun _ hx => (mem_product.mp (mem_filter.mp hx).1).1),Nat.cast_sum,
    mul_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s hs
  let f := fun x : ι × ι => p (x.1 - φ s x.2)
  have hc := comparisons_cs (S:=T ×ˢ T) (f:=f) (B:=(T-T.image (φ s)).image p)
    (fun x hx => mem_image_of_mem p (sub_mem_sub (mem_product.mp hx).1
      (mem_image_of_mem _ (mem_product.mp hx).2)))
  rw [card_product,← sq,← pow_mul,show (2:ℕ)*2=4 by decide] at hc
  apply le_trans (b:=(((T-T.image (φ s)).image p).card:ℝ) * (comparisons (T ×ˢ T) f).card)
    (by exact_mod_cast hc)
  apply mul_le_mul (h _ hs) _ (Nat.cast_nonneg _) hm
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => (s,(z.1.1,z.2.1),(z.1.2,z.2.2)))
  · intro z hz
    obtain ⟨h₀,h₁,h₂⟩ := mem_comparisons.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp h₀
    obtain ⟨hc,hd⟩ := mem_product.mp h₁
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_product.mpr
      ⟨mem_product.mpr ⟨ha,hc⟩,mem_product.mpr ⟨hb,hd⟩⟩⟩,h₂⟩,rfl⟩
  · intro x _ y _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Prod.ext e.2.1.1 e.2.2.1) (Prod.ext e.2.1.2 e.2.2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tuples_max {D : Finset (α × (ι × ι) × ι × ι)} (p : ι →+ κ)
    (h₁ : ∀ x ∈ D, x.2.1 ∈ ties T p ∧ x.2.2 ∈ ties T p)
    (hm : 0 ≤ M)
    (he : ∀ F ⊆ D, (∀ x ∈ F, ∀ y ∈ F, x.2 = y.2) → (F.card:ℝ) ≤ M) :
    (D.card:ℝ) ≤ ((ties T p).card:ℝ)^2 * M := by
  apply Spatial.count_by (I:=ties T p ×ˢ ties T p) (f:=Prod.snd)
    (fun _ hx => mem_product.mpr (h₁ _ hx)) _ hm he
  rw [card_product,Nat.cast_mul,sq]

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

variable {r q t a b z d N M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem collision_arith
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hq : 0 < q) (hz : 0 < z)
    (hm : 0 ≤ M) (hd : 0 ≤ d)
    (h₁ : s*t^4 ≤ M*r*a)
    (h₂ : a ≤ b*M)
    (h₃ : b ≤ d^2 * (M*s/q))
    (h₄ : d*z ≤ M*t^2) :
    z^2*q ≤ M^5*r := by
  have hx : s*t^4 ≤ M*r*(d^2*(M*s/q)*M) :=
    h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans
      (mul_le_mul_of_nonneg_right h₃ hm)) (by positivity))
  rw [← mul_div_assoc,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hq] at hx
  have hy := pow_le_pow_left₀ (by positivity) h₄ 2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < s*t^4)
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg z),
    mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ M^3*r*s)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratio_arith (hm : 1 ≤ M) (hq : 0 < q)
    (hz : 1 ≤ z) (h₁ : z^2*q ≤ M^5*r) (h₂ : r ≤ q*z)
    (h₃ : a ≤ M*z^8) : q*a ≤ M^46*r := by
  have hp : 0 < z := by linarith
  have hb : 0 < M := by linarith
  have h₄ : z ≤ M^5 :=
    le_of_mul_le_mul_left (by linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ M^5)]) (mul_pos hp hq)
  have h₅ : a ≤ M^41 := h₃.trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h₄ 8) hb.le).trans_eq (by ring))
  have h₆ : q ≤ M^5*r := le_trans (le_mul_of_one_le_left hq.le (one_le_pow₀ hz)) h₁
  exact (mul_le_mul_of_nonneg_left h₅ hq.le).trans
    ((mul_le_mul_of_nonneg_right h₆ (by positivity : 0 ≤ M^41)).trans_eq (by ring))

variable {β : Type*} [DecidableEq β] {L : Finset β}
    {value size : Finset β → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratio_max (hm : 1 ≤ M) (h₀ : ∀ I ⊆ L, 0 < value I)
    (h₁ : ∀ I ⊆ L, 1 ≤ size I)
    (h₂ : ∀ J ⊆ L, ∀ I ⊆ J, value (J \ I)*value I = value J)
    (h₃ : ∀ I ⊆ L, value I ≤ M*(size I)^8)
    (h₄ : ∀ J ⊆ L, ∃ I ⊆ J, (size I)^2*value (J \ I) ≤ M^5*size J) :
    value L ≤ M^46*size L := by
  obtain ⟨J,hJ,he⟩ := L.powerset.exists_max_image (fun I => value I / size I) (powerset_nonempty _)
  have hj := mem_powerset.mp hJ
  obtain ⟨I,hi,hh⟩ := h₄ _ hj
  have hs (D) (hd : D ⊆ L) : 0 < size D := zero_lt_one.trans_le (h₁ D hd)
  have ht := he I (mem_powerset.mpr (hi.trans hj))
  rw [div_le_div_iff₀ (hs _ (hi.trans hj)) (hs _ hj),← h₂ _ hj _ hi] at ht
  have hu := le_of_mul_le_mul_left
    (by linarith only [ht] : value I * size J ≤ value I * (value (J \ I)*size I))
    (h₀ _ (hi.trans hj))
  apply (div_le_iff₀ (hs _ Subset.rfl)).mp
  apply (he L (mem_powerset.mpr Subset.rfl)).trans
  rw [div_le_iff₀ (hs _ hj),← h₂ _ hj _ hi]
  exact ratio_arith hm (h₀ _ (sdiff_subset.trans hj)) (h₁ _ (hi.trans hj))
    hh hu (h₃ _ (hi.trans hj))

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

variable [AddCommGroup ι] [AddCommGroup κ] {T : Finset ι} {M : ℝ}
    {S : Finset α} {φ : α → ι ≃+ ι}
    {β : Type*} [DecidableEq β] {L : Finset β} {p : Finset β → ι →+ κ}
    {same : Finset β → α → α → Prop} {value : Finset β → ℝ}

structure SplitCollision (S : Finset α) (T : Finset ι)
    (φ : α → ι ≃+ ι) (p : Finset β → ι →+ κ)
    (same : Finset β → α → α → Prop) (J : Finset β) where
  color : (ι × ι) → Finset β
  sub : ∀ w, color w ⊆ J
  ties : ∀ z ∈ tuples S T (p J) φ, z.2.1 ∈ Local.ties T (p (color z.2.2)) ∧
    z.2.2 ∈ Local.ties T (p (color z.2.2))
  code : ∀ z ∈ tuples S T (p J) φ, ∀ w ∈ tuples S T (p J) φ,
    z.2 = w.2 → same (J \ color z.2.2) z.1 w.1

structure CollisionLaw (S : Finset α) (T : Finset ι) (M : ℝ) (L : Finset β)
    (φ : α → ι ≃+ ι) (p : Finset β → ι →+ κ)
    (same : Finset β → α → α → Prop) (value : Finset β → ℝ) : Prop where
  pos : 1 ≤ M
  cost : ((2:ℝ)^L.card) ≤ M
  src : S.Nonempty
  tgt : T.Nonempty
  weight : ∀ I ⊆ L, 0 < value I
  mult : ∀ J ⊆ L, ∀ I ⊆ J, value (J \ I)*value I = value J
  freq : ∀ I ⊆ L, ((ties T (p I)).card:ℝ)*(T.image (p I)).card ≤ M*T.card^2
  mix : ∀ I ⊆ L, ∀ s ∈ S,
    (((T-T.image (φ s)).image (p I)).card:ℝ) ≤ M*(T.image (p I)).card
  atom : ∀ I ⊆ L, ∀ F ⊆ S, (∀ x ∈ F, ∀ y ∈ F, same I x y) →
    (F.card:ℝ)*value I ≤ M*S.card
  split : ∀ I ⊆ L, Nonempty (SplitCollision S T φ p same I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CollisionLaw.part (c : CollisionLaw S T M L φ p same value)
    (J) (hj : J ⊆ L) :
    ∃ I ⊆ J, ((T.image (p I)).card:ℝ)^2*value (J \ I) ≤ M^5*(T.image (p J)).card := by
  obtain ⟨sp⟩ := c.split J hj
  let D := tuples S T (p J) φ
  obtain ⟨W,hw,hc,he⟩ := Additive.pool (fun z => sp.color z.2.2) (powerset_nonempty J)
    (D:=D) (fun _ _ => mem_powerset.mpr (sp.sub _))
  have hm : 0 < M := zero_lt_one.trans_le c.pos
  have h₀ := tuples_min (p J) (by positivity) (c.mix J hj)
  have h₁ : (D.card:ℝ) ≤ W.card * M := by
    apply (Nat.cast_le.mpr hc).trans
    rw [Nat.cast_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_le_card hj)).trans c.cost
  have hs := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.src)
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr c.tgt)
  have hp := (by positivity : 0 < (S.card:ℝ)*T.card^4).trans_le h₀
  have hd : (0:ℝ) < D.card := pos_of_mul_pos_right hp (by positivity)
  have hh := pos_of_mul_pos_left (hd.trans_le h₁) hm.le
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp hh)
  let I := sp.color z.2.2
  have hi : I ⊆ J := sp.sub _
  have hi' := hi.trans hj
  have hj' : J \ I ⊆ L := sdiff_subset.trans hj
  have hq := c.weight _ hj'
  have h₂ : (W.card:ℝ) ≤ ((ties T (p I)).card:ℝ)^2*(M*S.card/value (J \ I)) := by
    apply tuples_max _ _ (by positivity)
    · intro F hf hg
      rw [le_div_iff₀ hq]
      have hu : F.image Prod.fst ⊆ S := image_subset_iff.mpr fun _ hx =>
        (mem_product.mp (mem_filter.mp (hw (hf hx))).1).1
      have hin : Set.InjOn Prod.fst (F : Set (α × (ι × ι) × ι × ι)) :=
        fun _ hx _ hy h => Prod.ext h (hg _ hx _ hy)
      rw [← card_image_of_injOn hin]
      apply c.atom _ hj' _ hu
      intro s hs t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      have h' := sp.code _ (hw (hf hx)) _ (hw (hf hy)) (hg _ hx _ hy)
      rw [he _ (hf hx) _ hz] at h'
      exact h'
    · intro x hx
      have h' := sp.ties _ (hw hx)
      rw [he _ hx _ hz] at h'
      exact h'
  exact ⟨I,hi,collision_arith hs ht
    (Nat.cast_pos.mpr (card_pos.mpr (c.tgt.image _))) hq
    (Nat.cast_pos.mpr (card_pos.mpr (c.tgt.image _))) hm.le (Nat.cast_nonneg _)
    h₀ h₁ h₂ (c.freq I hi')⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem CollisionLaw.bound (c : CollisionLaw S T M L φ p same value)
    (h : ∀ I ⊆ L, value I ≤ M*((T.image (p I)).card:ℝ)^8) :
    value L ≤ M^46*(T.image (p L)).card :=
  ratio_max (size:=fun I => (T.image (p I)).card) c.pos c.weight
    (fun _ _ => by exact_mod_cast card_pos.mpr (c.tgt.image _)) c.mult h c.part

end Erdos89.Local

end
end
