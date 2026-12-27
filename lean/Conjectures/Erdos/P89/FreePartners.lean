import Mathlib
import Conjectures.Erdos.P89.LargeOrders

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- FreePartners -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

structure Chosen (X : Axis P F b) (p : Place F.K) (u : ℝ) : Prop where
  lower : P.card/u ≤ (X.interior p P).card
  diffuse : ∀ t, freq (X.interior p P) (X.residue p) t < P.card/u

structure Typical (X : Axis P F b) (p : Place F.K) (u : ℝ) : Prop extends Chosen X p u where
  outside : ((P \ X.interior p P).card:ℝ) < P.card/u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def GoodAt (L : Pair P F) (p : Place F.K) (u : ℝ) := ∀ b, Typical (L b) p u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma choose_all (h : Realization P F) (ps : ι → Place F.K) (hu : 1 ≤ u)
    (hp : 16*u < P.card) : ∃ axes : ι → Pair P F, ∀ i b, Chosen (axes i b) (ps i) u := by
  have hu' : 0 < u := by linarith
  have hh (i : ι) (b) : ∃ X : Axis P F b, Chosen X (ps i) u := by
    obtain ⟨X,h1,h2⟩ := (Axis.original h b).ball (ps i) (Subset.refl _)
      (by rw [lt_div_iff₀ hu']; linarith : (1:ℝ) < P.card/u)
      (div_le_self (Nat.cast_nonneg _) hu)
    exact ⟨X,h1,h2⟩
  choose axes hax using hh
  exact ⟨axes,hax⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma bad_rectangle (h : Realization P F) (hu : 1 ≤ u) (hp : 16*u < P.card)
    (hc : Chosen X p u) (hb : ¬ Typical X p u) :
    ∃ U ⊆ P, ∃ V ⊆ P, (P.card:ℝ)^2 ≤ (256*u^2)*U.card*V.card ∧
      Split (F:=F) P U V p := by
  let Q := X.interior p P
  have h₁ : P.card/u ≤ Q.card := hc.lower
  have h₂ : P.card/u ≤ (P \ Q).card := le_of_not_gt fun h' => hb ⟨hc,h'⟩
  have hu' : 0 < u := by linarith
  have ht : 16 < Q.card := by
    exact_mod_cast (lt_of_lt_of_le ((lt_div_iff₀ hu').mpr hp) h₁)
  obtain ⟨U,hU,V,hV,hu₀,hv₀,Y,hsep⟩ := other_coordinate (Axis.original h (!b))
    p (interior_sub X p P) ht (P \ Q)
  refine ⟨U,hU.trans (interior_sub ..),V,hV.trans sdiff_subset,?_,
    b,X,Y,inside_sub (X.inside_interior p P) hU,fun _ hx => Axis.outside (hV hx),hsep⟩
  have h₃ : (P.card:ℝ)/u ≤ 16*U.card := h₁.trans (by exact_mod_cast hu₀)
  have h₄ : (P.card:ℝ)/u ≤ 16*V.card := h₂.trans (by exact_mod_cast hv₀)
  exact (sq (P.card:ℝ)).le.trans
    ((mul_le_mul ((div_le_iff₀ hu').mp h₃) ((div_le_iff₀ hu').mp h₄)
      (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Campaign.typical (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
    (h : Realization P F) (hu : 1 ≤ u) (hp : 16*u < P.card)
    (ha : 1 ≤ a) (hn : a ≤ n) (h₀ : 1024*(a:ℝ) ≤ u)
    (hR : 3*(4*(256*u^2))^(a+1) ≤ R)
    (hbig : ∀ D ⊆ I, D.card = a → M^9204 < Classes.prodP ps D) :
    ∃ (axes : ι → Pair P F) (O : Finset ι), O ⊆ I ∧ ((I \ O).card:ℝ) ≤ u^3 ∧
      ∀ i ∈ O, GoodAt (axes i) (ps i) u := by
  obtain ⟨axes,ha'⟩ := choose_all h ps hu hp
  let O := I.filter fun i => GoodAt (axes i) (ps i) u
  refine ⟨axes,O,filter_subset ..,?_,fun _ hi => (mem_filter.mp hi).2⟩
  have hh : (I \ O).card < 4*(256*u^2)*a := by
    refine c.no_family (u:=256*u^2) (a:=a) sdiff_subset (by positivity) ha hn hR ?_ ?_
    · assumption
    intro i hi
    obtain ⟨hi,hb⟩ := mem_sdiff.mp hi
    obtain ⟨b,hb⟩ := not_forall.mp (fun h' => hb (mem_filter.mpr ⟨hi,h'⟩))
    exact bad_rectangle h hu hp (ha' i b) hb
  exact hh.le.trans (by nlinarith [mul_le_mul_of_nonneg_right h₀ (sq_nonneg u)])
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma separate_all {α : Type} {β : α → Type} [∀ j, DecidableEq (β j)]
    (D : Finset α) (f : ∀ j, ℂ → β j)
    (h : ∀ j ∈ D, ∀ t, (4:ℝ)^D.card * freq V (f j) t ≤ V.card) (U : Finset ℂ) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, (U.card:ℝ) ≤ 4^D.card * U'.card ∧
      (V.card:ℝ) ≤ 4^D.card * V'.card ∧
      ∀ j ∈ D, ∀ x ∈ U', ∀ y ∈ V', f j x ≠ f j y := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨U,Subset.refl _,V,Subset.refl _,by simp,by simp,by simp⟩
  | @insert j D hj ih =>
    rw [card_insert_of_notMem hj] at *
    have h' : ∀ i ∈ D, ∀ t, (4:ℝ)^D.card * freq V (f i) t ≤ V.card := by
      intro i hi t
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4)
        (Nat.le_succ _)) (by unfold freq; positivity)).trans (h i (mem_insert_of_mem hi) t)
    obtain ⟨U₁,hU₁,V₁,hV₁,hu,hv,hf⟩ := ih h'
    have hj' (t) : 4 * (V₁.filter fun y => f j y = t).card ≤ V₁.card := by
      have he : (4:ℝ)^D.card * (4 * freq V₁ (f j) t) ≤ (4:ℝ)^D.card * V₁.card := by
        rw [← mul_assoc, ← pow_succ]
        have hm : freq V₁ (f j) t ≤ freq V (f j) t :=
          Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hV₁))
        exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans
          ((h j (mem_insert_self ..) t).trans hv)
      have he' := le_of_mul_le_mul_left he (by positivity)
      unfold freq at he'
      exact_mod_cast he'
    obtain ⟨S,hS,T,hT,h₁,h₂,h₃⟩ := distinct_labels (D:=U₁) (f j) hj'
    simp only [pow_succ, mul_assoc]
    refine ⟨S,hS.trans hU₁,T,hT.trans hV₁,hu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),
      hv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)),?_⟩
    · exact_mod_cast (show U₁.card ≤ 4*S.card by omega)
    · exact_mod_cast h₂
    intro i hi x hx y hy
    rcases mem_insert.mp hi with rfl|hi
    · exact h₃ x hx y hy
    exact hf i hi x (hS hx) y (hT hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def overhead (n : ℕ) : ℝ := 4^(2*n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma overhead_mono (hn : m ≤ n) : overhead m ≤ overhead n :=
  pow_le_pow_right₀ (by norm_num) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma overhead_one (n : ℕ) : 1 ≤ overhead n := one_le_pow₀ (by norm_num)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma overhead_card (n : ℕ) : (n:ℝ) ≤ overhead n := by
  have h : n ≤ (4:ℕ)^(2*n) := (Nat.lt_two_pow_self (n:=n)).le.trans
    ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold overhead
  exact_mod_cast h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def inside (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) :=
  P.filter fun x => ∀ i ∈ O, x ∈ (axes i).common (ps i) P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma inside_sub_P : inside axes ps O ⊆ P := filter_subset ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma inside_anti (h : O ⊆ O') : inside axes ps O' ⊆ inside axes ps O :=
  fun _ hx => mem_filter.mpr ⟨inside_sub_P hx, fun _ hi => (mem_filter.mp hx).2 _ (h hi)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma inside_axis (hi : i ∈ O) (b : Bool) :
    (axes i b).inside (ps i) (inside axes ps O) :=
  fun _ hx => (Pair.common_iff.mp ((mem_filter.mp hx).2 i hi)).2 b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma inside_interior (hi : i ∈ O) (b : Bool) :
    inside axes ps O ⊆ (axes i b).interior (ps i) P :=
  fun _ hx => mem_filter.mpr ⟨inside_sub_P hx, inside_axis hi b _ hx⟩

structure GoodList (I : Finset ι) (ps : ι → Place F.K) (axes : ι → Pair P F)
    (u : ℝ) (n : ℕ) : Prop where
  good : ∀ i ∈ I, GoodAt (axes i) (ps i) u
  size : 100 * overhead n ≤ u
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable (d : GoodList I ps axes u n)
include d

namespace GoodList

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma big : 100 ≤ u := by linarith [d.size, overhead_one n]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma up : 0 < u := by linarith [d.big]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma total (ho : O ⊆ I) (hn : O.card ≤ n)
    (bad : ∀ i : ι, Bool → ℂ → Prop)
    (hb : ∀ x ∈ S, ∃ i ∈ O, ∃ b, bad i b x)
    (hc : ∀ i ∈ O, ∀ b, ∀ A ⊆ S, (∀ x ∈ A, bad i b x) → (A.card:ℝ) ≤ P.card/u) :
    (S.card:ℝ) ≤ 2*overhead n*(P.card/u) := by
  have he : (O.card:ℝ) ≤ overhead n := (Nat.cast_le.mpr hn).trans (overhead_card n)
  have hu := d.up
  apply (Classes.by_options (I:=O ×ˢ (univ : Finset Bool)) (X:=(P.card:ℝ)/u)
    (fun x j => bad j.1 j.2 x) (D:=S) ?_ ?_).trans
  · simp only [card_product, card_univ, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro x hx
    obtain ⟨i,hi,b,h⟩ := hb x hx
    exact ⟨(i,b),mem_product.mpr ⟨hi,mem_univ _⟩,h⟩
  · exact fun j hj => hc _ (mem_product.mp hj).1 _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma inside_loss (ho : O ⊆ I) (hn : O.card ≤ n) :
    ((P \ inside axes ps O).card:ℝ) ≤ 2*overhead n*(P.card/u) := by
  apply d.total ho hn (fun i b x => x ∈ P \ (axes i b).interior (ps i) P)
  · intro x hx
    obtain ⟨hx,h⟩ := mem_sdiff.mp hx
    by_contra! he
    refine h (mem_filter.mpr ⟨hx, fun i hi => Pair.common_iff.mpr ⟨hx,fun b => ?_⟩⟩)
    exact le_of_not_gt fun ht =>
      he i hi b (mem_sdiff.mpr ⟨hx,fun hx' => ht.not_ge (mem_filter.mp hx').2⟩)
  · intro i hi b A _ h
    exact (Nat.cast_le.mpr (card_le_card (show A ⊆ _ from fun x hx => h x hx))).trans
      (d.good _ (ho hi) b).outside.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma inside_size (ho : O ⊆ I) (hn : O.card ≤ n) :
    (P.card:ℝ) ≤ 2*(inside axes ps O).card := by
  have h := d.inside_loss ho hn
  have h1 : (((P \ inside axes ps O).card:ℝ) + (inside axes ps O).card) = P.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (s:=inside axes ps O) inside_sub_P
  have he : 2 * overhead n * (P.card/u) ≤ (P.card:ℝ)/2 := by
    rw [← mul_div_assoc, div_le_iff₀ d.up]
    nlinarith [mul_le_mul_of_nonneg_right d.size (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card),
      mul_nonneg (show 0 ≤ overhead n by linarith [overhead_one n])
        (Nat.cast_nonneg P.card : (0:ℝ) ≤ P.card)]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma separated (ho : O ⊆ I) (hn : O.card ≤ n)
    (hR : u^4 ≤ R) (hU : U ⊆ inside axes ps O) (hc : (P.card:ℝ)/u ≤ U.card) :
    ∃ S ⊆ U, ∃ V ⊆ inside axes ps O, (P.card:ℝ)^2 ≤ R*S.card*V.card ∧
      ∀ i ∈ O, ∀ b, (axes i b).Normal (ps i) S V := by
  let D := O ×ˢ (univ : Finset Bool)
  let f (j : ι × Bool) := (axes j.1 j.2).residue (ps j.1)
  have hu := d.up
  have hv := d.inside_size ho hn
  have hd : (4:ℝ)^D.card ≤ u/2 := by
    have h : (4:ℝ)^D.card = overhead O.card := by
      simp [D,overhead,mul_comm]
    rw [h]
    linarith [overhead_mono hn,d.size]
  have hh : ∀ j ∈ D, ∀ t, (4:ℝ)^D.card * freq (inside axes ps O) (f j) t ≤
      (inside axes ps O).card := by
    rintro ⟨i,b⟩ hj t
    have hi := (mem_product.mp hj).1
    have h₁ : freq (inside axes ps O) (f (i,b)) t ≤ P.card/u :=
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (inside_interior hi b)))).trans
        ((d.good i (ho hi) b).diffuse t).le
    exact (mul_le_mul hd h₁ (by unfold freq; positivity) (by positivity)).trans
      (by rw [show u/2 * (P.card/u) = (P.card:ℝ)/2 by field_simp]; linarith)
  obtain ⟨S,hS,V,hV,hs,hv',he⟩ := separate_all D f hh U
  refine ⟨S,hS,V,hV,?_,fun i hi b => normal_of_distinct
    (inside_sub (inside_axis hi b) (hS.trans hU)) (inside_sub (inside_axis hi b) hV)
    (he (i,b) (mem_product.mpr ⟨hi, mem_univ _⟩))⟩
  have hs₂ : (P.card:ℝ) ≤ u^2*S.card := ((div_le_iff₀ hu).mp (hc.trans hs)).trans
    (by rw [mul_comm _ u,sq,mul_assoc]; gcongr; linarith)
  have hv₂ : (P.card:ℝ) ≤ u^2*V.card := hv.trans
    ((mul_le_mul_of_nonneg_left hv' (by norm_num)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [d.big]) (by positivity)))
  calc
    _ ≤ u^2*S.card*(u^2*V.card) := by rw [sq (P.card:ℝ)]; gcongr
    _ = u^4*S.card*V.card := by ring
    _ ≤ _ := by gcongr

end GoodList
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev code (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (t : O → Bool) :=
  Classes.vec (fun i : O => axes i.val) (atList ps O) t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ThinAt (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (t : O → Bool)
    (M : ℝ) (x : ℂ) :=
  freq (inside axes ps O) (code axes ps O t) (code axes ps O t x) * Classes.prodP ps O ≤
    P.card * (2*M^9204)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def safe (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (M : ℝ) :=
  (inside axes ps O).filter fun x => ∀ D ⊆ O, ∀ t, ThinAt axes ps D t M x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma safe_inside : safe axes ps O M ⊆ inside axes ps O := filter_subset ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma safe_anti (h : O ⊆ O') : safe axes ps O' M ⊆ safe axes ps O M := by
  intro x hx
  obtain ⟨hx,h'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨inside_anti h hx,fun D hd => h' D (hd.trans h)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma safe_thin (hx : x ∈ safe axes ps O M) (t : O → Bool) : ThinAt axes ps O t M x :=
  (mem_filter.mp hx).2 O (Subset.refl _) t

namespace Campaign
variable (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
include c

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sub (ho : O ⊆ I) : Campaign P O ps C H R Y J N K Q Z B M k m n :=
  ⟨c.stage,c.ip.mono (coe_subset.mpr ho),fun _ hi => c.norm _ (ho hi),
    fun D hd => c.joint D (hd.trans ho)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma reserves : Reserves K Z B M k m := by
  have ho : (∅ : Finset ι) ⊆ I := empty_subset _
  exact (c.joint _ ho (by simp) (c.injective ho)).toReserves

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mp₁ : 1 ≤ M :=
  (one_le_pow₀ (show 1 ≤ Z by linarith [c.reserves.base])).trans c.reserves.extra

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma mp : 0 < M := by linarith [c.mp₁]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma pattern_lower (ho : O ⊆ I) (hn : O.card ≤ n)
    (hu : U ⊆ P) (hv : V ⊆ P) (hs : (P.card:ℝ)^2 ≤ R*U.card*V.card)
    (h : ∀ i ∈ O, ∀ b, (axes i b).Normal (ps i) U V) (t : O → Bool) :
    Classes.prodP ps O ≤ M^9204*((U.image (code axes ps O t)).card:ℝ) := by
  let X₀ : FinitePlace.Axes P F t := fun j => axes j.1.val _
  have h' : ∀ j : O × Bool, (X₀ j).Normal (atList ps O j.1) U V :=
    fun j => h _ j.1.property _
  have hh := one_pattern c.stage (c.injective ho) (c.joint _ ho hn _)
    (fun i => c.norm _ (ho i.property)) hu hv hs h'
  unfold Classes.prodP
  rw [← prod_attach, ← univ_eq_attach]
  exact hh

variable (d : GoodList I ps axes u n)
include d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma heavy (ho : O ⊆ I) (hn : O.card ≤ n) (hR : u^4 ≤ R)
    (t : O → Bool) (hu : U ⊆ inside axes ps O)
    (hb : ∀ x ∈ U, ¬ ThinAt axes ps O t M x) :
    (U.card:ℝ) ≤ P.card/u := by
  by_contra! hh
  obtain ⟨S,hS,V,hV,hs,hf⟩ := d.separated ho hn hR hu hh.le
  have he := c.pattern_lower ho hn (hS.trans (hu.trans inside_sub_P)) (hV.trans inside_sub_P)
    hs hf t
  have hm := c.mp
  have hp := Classes.prime_product_pos ps O
  let A := inside axes ps O
  let f := code axes ps O t
  have hsplit : M^9204 = (M^78)^118 := by
    rw [← pow_mul,show (78:ℕ)*118 = 9204 by decide]
  rw [hsplit] at he
  simp only [ThinAt,hsplit] at hb
  have hm' : 0 < 2*(M^78)^118 := by positivity
  have hsub : S.image f ⊆ occupied A f (Classes.prodP ps O / (2*(M^78)^118)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_image_of_mem _ (hu (hS hx)),?_⟩
    rw [← mul_div_assoc, le_div_iff₀ hm']
    have ha : (A.card:ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card inside_sub_P)
    exact (mul_le_mul_of_nonneg_right ha hm'.le).trans (le_of_not_ge (hb x (hS hx)))
  have ha : 0 < A.card := by
    have h' : 0 < (A.card:ℝ) := by linarith [c.stage.np,d.inside_size ho hn]
    exact_mod_cast h'
  have ht := (Nat.cast_le.mpr (card_le_card hsub)).trans (occupied_card ha f (by positivity))
  have hf' := he.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ hm'] at hf'
  nlinarith only [hf', mul_pos hp (show 0 < (M^78)^118 by positivity)]

end Campaign
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma loss_trans {α : Type} [DecidableEq α] {X Y Z : Finset α}
    (hx : ((X \ Y).card:ℝ) ≤ u) (hy : ((Y \ Z).card:ℝ) ≤ v) :
    ((X \ Z).card:ℝ) ≤ u+v := by
  have h : X \ Z ⊆ (X \ Y) ∪ (Y \ Z) := by
    intro x hx
    simp only [mem_union,mem_sdiff] at *
    tauto
  exact (Nat.cast_le.mpr ((card_le_card h).trans (card_union_le _ _))).trans
    (by rw [Nat.cast_add]; exact add_le_add hx hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def partner (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (M : ℝ) (x : ℂ) :=
  (safe axes ps O M).filter fun y => ∀ i ∈ O, ∀ b,
    (axes i b).residue (ps i) x ≠ (axes i b).residue (ps i) y

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma partner_safe : partner axes ps O M x ⊆ safe axes ps O M := filter_subset ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma partner_ne (hy : y ∈ partner axes ps O M x) (hi : i ∈ O) (b : Bool) :
    (axes i b).residue (ps i) x ≠ (axes i b).residue (ps i) y :=
  (mem_filter.mp hy).2 i hi b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma partner_anti (h : O ⊆ O') : partner axes ps O' M x ⊆ partner axes ps O M x := by
  intro y hy
  exact mem_filter.mpr ⟨safe_anti h (partner_safe hy),fun _ hi => partner_ne hy (h hi)⟩

namespace Campaign
variable (c : Campaign P I ps C H R Y J N K Q Z B M k m n)
variable (d : GoodList I ps axes u n)
include c d

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma safe_loss (ho : O ⊆ I) (hn : O.card ≤ n) (hR : u^4 ≤ R) :
    ((P \ safe axes ps O M).card:ℝ) ≤ 3*overhead n*(P.card/u) := by
  have hu := d.up
  have hb : ((inside axes ps O \ safe axes ps O M).card:ℝ) ≤ overhead n*(P.card/u) := by
    apply (Classes.by_options (I:=O.powerset)
      (fun x D => ∃ t, ¬ ThinAt axes ps D t M x) (X:=2^n*(P.card/u)) ?_ ?_).trans
    · rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc (2:ℝ)^O.card * 2^n
        _ ≤ (2:ℝ)^n * 2^n := by gcongr; norm_num
        _ = (2:ℝ)^(2*n) := by rw [two_mul,pow_add]
        _ ≤ (4:ℝ)^(2*n) := by gcongr; norm_num
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      by_contra! h
      exact hx' (mem_filter.mpr ⟨hx, fun D hd => h D (mem_powerset.mpr hd)⟩)
    intro D hd A hA h
    have hd := mem_powerset.mp hd
    have hl := (card_le_card hd).trans hn
    apply (Classes.by_options (I:=(univ : Finset (D → Bool))) (X:=(P.card:ℝ)/u)
      (fun x t => ¬ ThinAt axes ps D t M x) (D:=A) ?_ ?_).trans
    · simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
        Nat.cast_pow,Nat.cast_ofNat]
      gcongr
      norm_num
    · intro x hx
      obtain ⟨t,ht⟩ := h x hx
      exact ⟨t,mem_univ _,ht⟩
    · exact fun t _ S hS => c.heavy d (hd.trans ho) hl hR t
        (hS.trans (hA.trans (sdiff_subset.trans (inside_anti hd))))
  exact (loss_trans (d.inside_loss ho hn) hb).trans_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma partner_loss (ho : O ⊆ I) (hn : O.card ≤ n) (hR : u^4 ≤ R) (x : ℂ) :
    ((P \ partner axes ps O M x).card:ℝ) ≤ 5*overhead n*(P.card/u) := by
  have hb : ((safe axes ps O M \ partner axes ps O M x).card:ℝ) ≤
      2*overhead n*(P.card/u) := by
    apply d.total ho hn (fun i b y => (axes i b).residue (ps i) y = (axes i b).residue (ps i) x)
    · intro y hy
      obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
      by_contra! h
      exact hy' (mem_filter.mpr ⟨hy,fun i hi b => (h i hi b).symm⟩)
    intro i hi b A hA h
    have he : A ⊆ ((axes i b).interior (ps i) P).filter fun y =>
        (axes i b).residue (ps i) y = (axes i b).residue (ps i) x :=
      fun _ hy => mem_filter.mpr ⟨inside_interior hi b (safe_inside (mem_sdiff.mp (hA hy)).1),h _ hy⟩
    exact (Nat.cast_le.mpr (card_le_card he)).trans ((d.good i (ho hi) b).diffuse _).le
  exact (loss_trans (c.safe_loss d ho hn hR) hb).trans_eq (by ring)

end Campaign
end Erdos89.Small

end
end


/- Prescribed -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {w₀ : Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma last_mark (r : Regular P C H) (h : Good P H A)
    (hs : D ⊆ P ×ˢ P) (hd : ∀ z ∈ A, right z ∈ D) (f : Segment → α)
    (he : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w → f (right z) = f (right w))
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hc : ∀ i, ((Local.bin D f i).card:ℝ)*Z^8 ≤ (P.card:ℝ)^2) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  rw [← card_image_of_injective _ backwards_injective]
  apply one_mark r h.back hs _ f _ hz hh hc
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    exact hd z hz'
  intro z hz w hw he'
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
  rw [backwards_motion (h.all hz'), backwards_motion (h.all hw')] at he'
  exact he z hz' w hw' he'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rare_target (r : Regular P C H) (h : Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H) (f : ℂ → α)
    (hl : ∀ z ∈ A, ¬weighty P f (Z^8) z.2.1)
    (hf : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w → f z.2.1 = f w.2.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  let V := P.filter fun x => ¬weighty P f (Z^8) x
  have hs : ∀ z ∈ A, left z ∈ P ×ˢ V := fun z hz => mem_product.mpr
    ⟨(h.sides.inside z hz).1, mem_filter.mpr ⟨(h.sides.inside z hz).2, hl z hz⟩⟩
  apply one_mark r h (product_subset_product (Subset.refl _) (filter_subset ..))
    hs (fun s => f s.2) hf hz hh
  intro i
  let W := V.filter fun x => f x = i
  have hV : (W.card:ℝ)*Z^8 ≤ P.card := by
    rcases eq_empty_or_nonempty W with he|⟨x,hx⟩
    · simp [he]
    obtain ⟨hx',rfl⟩ := mem_filter.mp hx
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (show V ⊆ P from filter_subset ..))))
      (by positivity)).trans (le_of_not_ge (mem_filter.mp hx').2)
  have hb : Local.bin (P ×ˢ V) (fun s => f s.2) i ⊆ P ×ˢ W := by
    intro s hs
    obtain ⟨hs,hf⟩ := mem_filter.mp hs
    exact mem_product.mpr ⟨(mem_product.mp hs).1,mem_filter.mpr ⟨(mem_product.mp hs).2,hf⟩⟩
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hb)) (by positivity)).trans
  rw [card_product,Nat.cast_mul,mul_assoc,sq]
  exact mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma thin_mark (r : Regular P C H) (h : Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (t : O → Bool) (hp : 2*M^9204*Z^8 ≤ Classes.prodP ps O)
    (hs : ∀ z ∈ A, z.1.2 ∈ safe axes ps O M)
    (f : Segment → α)
    (he : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w → f (right z) = f (right w))
    (hi : ∀ s s' : Segment, s.2 = s'.2 → f s = f s' →
      code axes ps O t s.1 = code axes ps O t s'.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  let V := safe axes ps O M
  have hV : V ⊆ P := safe_inside.trans inside_sub_P
  have hd : ∀ z ∈ A, right z ∈ V ×ˢ P := by
    intro z hz
    exact mem_product.mpr ⟨hs z hz, (mem_offDiag.mp (mem_comparisons.mp (h.all hz)).2.1).2.1⟩
  apply last_mark r h (product_subset_product hV (Subset.refl _)) hd f he hz hh
  have hz' : 0 < Z := by linarith
  intro i
  rw [← le_div_iff₀ (by positivity : 0 < Z^8),sq,mul_div_assoc]
  apply Spatial.count_by (f:=Prod.snd) (I:=P)
    (fun _ hx => (mem_product.mp (mem_filter.mp hx).1).2) le_rfl (by positivity)
  intro B hb he'
  rcases eq_empty_or_nonempty B with rfl|⟨s,hs⟩
  · rw [card_empty,Nat.cast_zero]; positivity
  have hf := safe_thin (mem_product.mp (mem_filter.mp (hb hs)).1).1 t
  let g := code axes ps O t
  have hc : B.card ≤ ((inside axes ps O).filter fun x => g x = g s.1).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro x hx
      obtain ⟨h',he⟩ := mem_filter.mp (hb hx)
      exact mem_filter.mpr ⟨safe_inside (mem_product.mp h').1,
        hi x s (he' x hx s hs) (he.trans (mem_filter.mp (hb hs)).2.symm)⟩
    exact fun _ hx _ hy hh => Prod.ext hh (he' _ hx _ hy)
  apply (Nat.cast_le.mpr hc).trans
  change freq (inside axes ps O) g (g s.1) ≤ (P.card:ℝ)/Z^8
  rw [le_div_iff₀ (by positivity : 0 < Z^8)]
  have hq := Classes.prime_product_pos ps O
  apply le_of_mul_le_mul_right _ hq
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _))
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {r : Comparison} {t : O → Bool}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma movable (h : z ∈ all P) : Classes.Movable false P (ofPair z) := by
  refine ⟨unit h,?_⟩
  rw [Classes.num_self,Spatial.mass]
  exact_mod_cast (show 2 ≤ Spin.freq false P (ofPair z) from Spin.freq_two false h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma end_diff (X : Axis P F b) (hz : z ∈ all P) (hr : r ∈ all P)
    (he : ofPair z = ofPair r) :
    X.atPt z.2.2 - X.atPt r.2.2 =
      X.coeff X (ofPair z) * (X.atPt z.1.2 - X.atPt r.1.2) := by
  rw [X.last X hz,X.last X hr,he]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma forced_residue (hz : z ∈ all P) (hr : r ∈ all P)
    (he : ofPair z = ofPair r) (ht : 1 < val p (X.coeff X (ofPair z)))
    (h₁ : val p (X.atPt z.1.2) ≤ 1) (h₂ : val p (X.atPt r.1.2) ≤ 1)
    (h₃ : val p (X.atPt z.2.2) ≤ 1) (h₄ : val p (X.atPt r.2.2) ≤ 1) :
    X.residue p z.1.2 = X.residue p r.1.2 := by
  apply (red_iff h₁ h₂).mpr
  have hb := (val p).map_sub_le h₃ h₄
  rw [end_diff X hz hr he,map_mul] at hb
  by_contra! h
  have hq := mul_le_mul_right h (val p (X.coeff X (ofPair z)))
  rw [mul_one] at hq
  exact ht.not_ge (hq.trans hb)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma end_tag (hz : z ∈ all P) (hr : r ∈ all P)
    (he : ofPair z = ofPair r) (ht : val p (X.coeff X (ofPair z)) = 1)
    (h₁ : val p (X.atPt z.1.2) ≤ 1) (h₂ : val p (X.atPt r.1.2) ≤ 1)
    (h₃ : val p (X.atPt z.2.2) ≤ 1) (h₄ : val p (X.atPt r.2.2) ≤ 1) :
    X.residue p z.2.2 - X.tag X p (ofPair z) * X.residue p z.1.2 =
      X.residue p r.2.2 - X.tag X p (ofPair z) * X.residue p r.1.2 := by
  have hh := congrArg (red p) (end_diff X hz hr he)
  rw [Classes.red_diff h₃ h₄, red_mul ht.le ((val p).map_sub_le h₁ h₂),
    Classes.red_diff h₁ h₂] at hh
  unfold Axis.residue Axis.tag
  linear_combination hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma first_coset (hz : z ∈ all P) (hr : r ∈ all P)
    (he : ofPair (opposite z) = ofPair (opposite r))
    (ht : val p (X.coeff X (ofPair z)) = 1)
    (h₁ : val p (X.atPt z.2.2) ≤ 1) (h₂ : val p (X.atPt r.2.2) ≤ 1) :
    cls p (X.atPt z.1.1) = cls p (X.atPt r.1.1) := by
  have he' : X.atPt z.2.2 - X.atPt r.2.2 =
      X.coeff X (ofPair (opposite z)) * (X.atPt z.1.1 - X.atPt r.1.1) := by
    change X.atPt (opposite z).2.1 - X.atPt (opposite r).2.1 = _
    rw [X.first X (opposite_mem hz),X.first X (opposite_mem hr),he]
    simp only [opposite]; ring
  have hh := (val p).map_sub_le h₁ h₂
  rw [he', map_mul,X.opposite_coeff X hz,Valuation.map_neg,ht,one_mul] at hh
  exact cls_eq.mpr hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma next_coset (hz : z ∈ all P) (hr : r ∈ all P)
    (he : ofPair (opposite z) = ofPair (opposite r))
    (ht : val p (X.coeff X (ofPair z)) = 1)
    (h₁ : val p (X.atPt z.1.2) ≤ 1) (h₂ : val p (X.atPt r.1.2) ≤ 1) :
    cls p (X.atPt z.2.1) = cls p (X.atPt r.2.1) := by
  apply cls_eq.mpr
  have he' : X.atPt z.2.1 - X.atPt r.2.1 =
      X.coeff X (ofPair (opposite z)) * (X.atPt z.1.2 - X.atPt r.1.2) :=
    end_diff X (opposite_mem hz) (opposite_mem hr) he
  rw [he',map_mul,X.opposite_coeff X hz,Valuation.map_neg,ht,one_mul]
  exact (val p).map_sub_le h₁ h₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma far_delta {s : Segment} (h₁ : 1 < val p (X.atPt s.1)) (h₂ : val p (X.atPt s.2) ≤ 1) :
    1 < val p (X.delta s) := by
  by_contra! h
  have := (val p).map_sub_le h₂ h
  rw [Axis.delta,sub_sub_cancel] at this
  exact h₁.not_ge this

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma same_tag (hz : z ∈ all P) (hr : r ∈ all P)
    (ht : val p (X.coeff X (ofPair z)) = 1) (ht' : val p (X.coeff X (ofPair r)) = 1)
    (h₁ : val p (X.atPt z.1.2) ≤ 1) (h₂ : val p (X.atPt r.1.2) ≤ 1)
    (h₃ : val p (X.atPt z.2.2) ≤ 1) (h₄ : val p (X.atPt r.2.2) ≤ 1)
    (hx : 1 < val p (X.atPt z.1.1))
    (hs : cls p (X.atPt z.1.1) = cls p (X.atPt r.1.1))
    (htg : cls p (X.atPt z.2.1) = cls p (X.atPt r.2.1)) :
    X.tag X p (ofPair z) = X.tag X p (ofPair r) := by
  apply (red_iff ht.le ht'.le).mpr
  have hd {s t : Segment} (h : val p (X.atPt s.2) ≤ 1) (h' : val p (X.atPt t.2) ≤ 1)
      (he : cls p (X.atPt s.1) = cls p (X.atPt t.1)) :
      val p (X.delta s - X.delta t) ≤ 1 := by
    convert (val p).map_sub_le ((val p).map_sub_le h h') (cls_eq.mp he) using 2
    unfold Axis.delta; ring
  have hb : val p (X.coeff X (ofPair r) * (X.delta z.1 - X.delta r.1)) ≤ 1 := by
    rw [map_mul,ht',one_mul]
    exact hd h₁ h₂ hs
  have he := (val p).map_sub_le (hd h₃ h₄ htg) hb
  have he' : X.delta z.2 - X.delta r.2 - X.coeff X (ofPair r) * (X.delta z.1 - X.delta r.1) =
      (X.coeff X (ofPair z) - X.coeff X (ofPair r)) * X.delta z.1 := by
    rw [show X.delta z.2 = X.coeff X (ofPair z) * X.delta z.1 from X.moved (o:=false) X hz,
      show X.delta r.2 = X.coeff X (ofPair r) * X.delta r.1 from X.moved (o:=false) X hr]
    ring
  rw [he', map_mul] at he
  by_contra! h
  have hq := mul_le_mul_left h (val p (X.delta z.1))
  rw [one_mul] at hq
  exact (far_delta hx h₁).not_ge (hq.trans he)
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {r : Comparison} {t : O → Bool}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Ends (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (M : ℝ)
    (z : Comparison) := z.1.2 ∈ safe axes ps O M ∧ z.2.2 ∈ inside axes ps O

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ends.sub (h : Ends axes ps O M z) (ho : O' ⊆ O) : Ends axes ps O' M z :=
  ⟨safe_anti ho h.1,inside_anti ho h.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ends.left (h : Ends axes ps O M z) (i : O) (b : Bool) :
    val (ps i) ((axes i b).atPt z.1.2) ≤ 1 := inside_axis i.property b _ (safe_inside h.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Ends.right (h : Ends axes ps O M z) (i : O) (b : Bool) :
    val (ps i) ((axes i b).atPt z.2.2) ≤ 1 := inside_axis i.property b _ h.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Rising (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (t : O → Bool)
    (z : Comparison) :=
  ∀ i : O, 1 < val (ps i) ((axes i (t i)).coeff (axes i (t i)) (ofPair z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Level (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (t : O → Bool)
    (z : Comparison) :=
  ∀ i : O, val (ps i) ((axes i (t i)).coeff (axes i (t i)) (ofPair z)) = 1 ∧
    1 < val (ps i) ((axes i (t i)).atPt z.1.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cosets (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (t : O → Bool)
    (x : ℂ) : ∀ i : O, Coset (ps i) := fun i => cls (ps i) ((axes i (t i)).atPt x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma rising_cost (r : Regular P C H) (h : Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H) (hp : 2*M^9204*Z^8 ≤ Classes.prodP ps O)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (ht : ∀ z ∈ A, Rising axes ps O t z) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  apply thin_mark r h hz hh t hp (fun z hz => (hs z hz).1)
    (fun s => code axes ps O t s.1) _ (fun _ _ _ he => he)
  intro z hz w hw he
  funext i
  exact forced_residue (X:=axes i (t i)) (h.all hz) (h.all hw) he (ht z hz i)
    ((hs z hz).left i _) ((hs w hw).left i _) ((hs z hz).right i _) ((hs w hw).right i _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma tagged_cost (r : Regular P C H) (h : Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H) (hp : 2*M^9204*Z^8 ≤ Classes.prodP ps O)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (ht : ∀ z ∈ A, Level axes ps O t z)
    (hf : ∀ z ∈ A, ∀ w ∈ A,
      cosets axes ps O t z.1.1 = cosets axes ps O t w.1.1 ∧
      cosets axes ps O t z.2.1 = cosets axes ps O t w.2.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  obtain rfl|⟨z₀,h₀⟩ := eq_empty_or_nonempty A
  · rw [card_empty,Nat.cast_zero]; exact div_nonneg (scale_nn _ r.pos) (by linarith)
  let a (i : O) := (axes i (t i)).tag (axes i (t i)) (ps i) (ofPair z₀)
  let f (s : Segment) : ∀ i : O, Res (ps i) := fun i =>
    (axes i (t i)).residue (ps i) s.2 - a i * (axes i (t i)).residue (ps i) s.1
  apply thin_mark r h hz hh t hp (fun z hz => (hs z hz).1) f
  · intro z hz w hw he
    funext i
    have he' : a i = (axes i (t i)).tag (axes i (t i)) (ps i) (ofPair z) :=
      same_tag (X:=axes i (t i)) (h.all h₀) (h.all hz) (ht z₀ h₀ i).1 (ht z hz i).1
        ((hs z₀ h₀).left i _) ((hs z hz).left i _) ((hs z₀ h₀).right i _) ((hs z hz).right i _)
        (ht z₀ h₀ i).2 (congrFun (hf z₀ h₀ z hz).1 i) (congrFun (hf z₀ h₀ z hz).2 i)
    unfold f
    rw [he']
    exact end_tag (X:=axes i (t i)) (h.all hz) (h.all hw) he (ht z hz i).1
      ((hs z hz).left i _) ((hs w hw).left i _) ((hs z hz).right i _) ((hs w hw).right i _)
  intro s s' he he'
  funext i
  have ha : a i ≠ 0 := red_ne (ht z₀ h₀ i).1
  have hm := congrFun he' i
  unfold f at hm
  rw [he] at hm
  exact mul_left_cancel₀ ha (sub_right_inj.mp hm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma first_light (r : Regular P C H) (h : Both P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (ht : ∀ z ∈ A, Level axes ps O t z)
    (hl : ∀ z ∈ A, ¬weighty P (cosets axes ps O t) (Z^8) z.1.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  rw [← card_image_of_injective _ opposite_injective]
  apply rare_cost r h.other hz hh (cosets axes ps O t)
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    exact hl z hz'
  intro z hz w hw he
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
  funext i
  have hc := first_coset (X:=axes i (t i)) (h.direct.all hz') (h.direct.all hw') he
    (ht z hz' i).1 ((hs z hz').right i _) ((hs w hw').right i _)
  have hc' := cls_eq.mpr ((val (ps i)).map_sub_le
    ((hs z hz').right i (t i)) ((hs w hw').right i (t i)))
  exact congrArg₂ (· - ·) hc' hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma second_light (r : Regular P C H) (h : Both P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (ht : ∀ z ∈ A, Level axes ps O t z)
    (hl : ∀ z ∈ A, ¬weighty P (cosets axes ps O t) (Z^8) z.2.1) :
    (A.card:ℝ) ≤ Local.scale P C/Z := by
  rw [← card_image_of_injective _ Cells.flip_inj]
  apply rare_target r h.flip hz hh (cosets axes ps O t)
  · intro z hz
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
    exact hl z hz'
  intro z hz w hw he
  obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
  unfold Cells.flip at he
  rw [backwards_motion (opposite_mem (h.direct.all hz')),
    backwards_motion (opposite_mem (h.direct.all hw'))] at he
  funext i
  exact next_coset (z:=z) (r:=w) (X:=axes i (t i)) (h.direct.all hz') (h.direct.all hw') he
    (ht z hz' i).1 ((hs z hz').left i _) ((hs w hw').left i _)
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

variable {r : Comparison} {t : O → Bool}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma level_cost (r : Regular P C H) (h : Both P H A)
    (hz : 1024 ≤ Z) (hh : (Z^17)^4 ≤ H) (hp : 2*M^9204*(Z^17)^8 ≤ Classes.prodP ps O)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (ht : ∀ z ∈ A, Level axes ps O t z) :
    (A.card:ℝ) ≤ 3*(Local.scale P C/Z) := by
  have hz₁ : 1 ≤ Z := by linarith
  have hz' : 0 < Z := by linarith
  have hg : Z ≤ Z^17 := le_self_pow₀ hz₁ (by decide)
  have h₄ : Z^4 ≤ H := (pow_le_pow_left₀ hz'.le hg _).trans hh
  let f := cosets axes ps O t
  let p := weighty P f (Z^8)
  let e := Local.scale P C/Z
  have hn := scale_nn P r.pos
  have hh' : (A.card:ℝ) ≤ e + (e + e) := by
    apply Classes.card_or (D:=A) (x:=e) (y:=e+e) (fun z => ¬p z.1.1) (fun z => p z.1.1) (fun z _ => or_comm.mp (Classical.em (p z.1.1)))
    · exact fun _ hB h₁ => first_light r (h.mono hB) hz h₄
        (fun _ hx => hs _ (hB hx)) (fun _ hx => ht _ (hB hx)) h₁
    intro B hB h₁
    apply Classes.card_or (D:=B) (x:=e) (y:=e) (fun z => ¬p z.2.1) (fun z => p z.2.1) (fun z _ => or_comm.mp (Classical.em (p z.2.1)))
    · exact fun _ hE h₂ => second_light r (h.mono (hE.trans hB)) hz h₄
        (fun _ hx => hs _ (hB (hE hx))) (fun _ hx => ht _ (hB (hE hx))) h₂
    intro D hD h₂
    have hc := occupied_card r.nonempty f (by positivity : 0 ≤ Z^8)
    let J := occupied P f (Z^8)
    have hj : ((J ×ˢ J).card:ℝ) ≤ Z^8*Z^8 := by
      rw [card_product,Nat.cast_mul]
      exact mul_le_mul hc hc (Nat.cast_nonneg _) (by positivity)
    apply (Spatial.count_by (I:=J ×ˢ J) (f:=fun z : Comparison => (f z.1.1, f z.2.1))
      (M:=Local.scale P C/(Z^17)) ?_ hj (by positivity) ?_).trans
    · unfold e
      exact le_of_eq (by field_simp)
    · intro z hz
      have hy := h.direct.sides.inside z (hB (hD hz))
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem _ hy.1,h₁ _ (hD hz)⟩,
        mem_filter.mpr ⟨mem_image_of_mem _ hy.2,h₂ _ hz⟩⟩
    intro E hE he
    have he' := hE.trans (hD.trans hB)
    exact tagged_cost r (h.direct.mono he') (hz.trans hg) hh hp
      (fun _ hx => hs _ (he' hx)) (fun _ hx => ht _ (he' hx))
      (fun z hz w hw => Prod.mk.inj (he z hz w hw))
  exact hh'.trans_eq (by unfold e; ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma dichotomy (ho : 2*a ≤ O.card) (p q : ι → Prop)
    (hc : ∀ i ∈ O, p i ∨ q i) :
    ∃ D ∈ O.powersetCard a, (∀ i ∈ D, p i) ∨ (∀ i ∈ D, q i) := by
  by_cases h : a ≤ (O.filter p).card
  · obtain ⟨D,hD,hd⟩ := exists_subset_card_eq h
    exact ⟨D,mem_powersetCard.mpr ⟨hD.trans (filter_subset ..),hd⟩,
      Or.inl (fun i hi => (mem_filter.mp (hD hi)).2)⟩
  have h' : a ≤ (O.filter fun i => ¬p i).card := by
    have := card_filter_add_card_filter_not (s:=O) p
    omega
  obtain ⟨D,hD,hd⟩ := exists_subset_card_eq h'
  refine ⟨D,mem_powersetCard.mpr ⟨hD.trans (filter_subset ..),hd⟩,Or.inr ?_⟩
  intro i hi
  obtain ⟨hi,hpi⟩ := mem_filter.mp (hD hi)
  exact (hc i hi).resolve_left hpi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Out (axes : ι → Pair P F) (ps : ι → Place F.K) (O : Finset ι) (x : ℂ) :=
  ∀ i ∈ O, x ∈ (axes i).bad (ps i) P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma Out.sub (h : Out axes ps O x) (ho : O' ⊆ O) : Out axes ps O' x :=
  fun _ hi => h _ (ho hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma dichotomys (ho : 2*a ≤ O.card) (hz : z ∈ all P) (hx : Out axes ps O z.1.1) :
    ∃ D ∈ O.powersetCard a, ∃ t : D → Bool, Rising axes ps D t z ∨ Level axes ps D t z := by
  let v i b := val (ps i) ((axes i b).coeff (axes i b) (ofPair z))
  have h : ∀ i ∈ O, (∃ b, 1 < v i b) ∨ (∃ b, v i b = 1 ∧
      1 < val (ps i) ((axes i b).atPt z.1.1)) := by
    intro i hi
    by_cases ht : Classes.Straight (axes i) (ps i) false (ofPair z)
    · obtain ⟨b,hb⟩ := (Pair.bad_iff.mp (hx i hi)).2
      exact Or.inr ⟨b, ht b,hb⟩
    obtain ⟨b,hb,_⟩ := Classes.tilt_cases (movable hz) (Subset.refl _) ht
    exact Or.inl ⟨b,hb⟩
  obtain ⟨D,hd,hD|hD⟩ := dichotomy ho _ _ h
  · exact ⟨D,hd,fun i => (hD i i.property).choose,Or.inl fun i => (hD i i.property).choose_spec⟩
  · exact ⟨D,hd,fun i => (hD i i.property).choose,Or.inr fun i => (hD i i.property).choose_spec⟩
end Erdos89.Small

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Small
open Erdos89.Lattice Motion Local FinitePlace

variable {P U V W S U' V' : Finset ℂ} {F : StableField}
    {C H R Y J N K Q Z B M T L₀ u v w : ℝ} {k m n a l : ℕ}
    {b : Bool} {p : Place F.K} {X : Axis P F b} {x y : ℂ}
    {D E : Finset Segment} {A : Finset Comparison} {g : Motion} {s : Segment} {z : Comparison}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {axes : ι → Pair P F}
    {I O O' : Finset ι} {i : ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma sublists_card (hn : O.card ≤ n) (a : ℕ) :
    ((O.powersetCard a).card:ℝ) ≤ (2:ℝ)^n := by
  have he : O.powersetCard a ⊆ O.powerset :=
    fun _ hx => mem_powerset.mpr (mem_powersetCard.mp hx).1
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma choices_le (hn : O.card ≤ n) : (2:ℝ)^O.card ≤ overhead n :=
  (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show O.card ≤ 2*n by omega)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
lemma choices_prod (n : ℕ) : (2:ℝ)^n * 2^n ≤ overhead n := by
  unfold overhead
  rw [← pow_add,← two_mul]
  gcongr
  norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem prescribed (r : Regular P C H) (h : Both P H A)
    (hz : 1024 ≤ Z) (hh : (Z^17)^4 ≤ H)
    (hp : ∀ D ∈ O.powersetCard a, 2*M^9204*(Z^17)^8 ≤ Classes.prodP ps D)
    (ho : 2*a ≤ O.card) (hn : O.card ≤ n)
    (hs : ∀ z ∈ A, Ends axes ps O M z) (hx : ∀ z ∈ A, Out axes ps O z.1.1) :
    (A.card:ℝ) ≤ overhead n*(4*(Local.scale P C/Z)) := by
  have hz₁ : 1 ≤ Z := by linarith
  have hz' : 0 < Z := by linarith
  have hg : Z ≤ Z^17 := le_self_pow₀ hz₁ (by decide)
  have h₄ : Z^4 ≤ H := (pow_le_pow_left₀ hz'.le hg _).trans hh
  let e := Local.scale P C/Z
  have he : 0 ≤ e := div_nonneg (scale_nn _ r.pos) hz'.le
  apply (Classes.by_options (I:=O.powersetCard a) (D:=A) (X:=2^n*(4*e))
    (fun z D => ∃ t : D → Bool, Rising axes ps D t z ∨ Level axes ps D t z)
    (fun z hz => dichotomys ho (h.direct.all hz) (hx z hz)) ?_).trans
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (sublists_card hn a)
      (by positivity)).trans (choices_prod n)) (by positivity)
  intro D hd B hb ha
  have hD := (mem_powersetCard.mp hd).1
  have hm := (card_le_card hD).trans hn
  apply (Classes.by_options (I:=(univ : Finset (D → Bool))) (D:=B) (X:=4*e)
    (fun z t => Rising axes ps D t z ∨ Level axes ps D t z) ?_ ?_).trans
  · simp only [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
      Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hm) (by positivity)
  · intro z hz
    obtain ⟨t,ht⟩ := ha z hz
    exact ⟨t,mem_univ _,ht⟩
  intro t _ W hW ht
  have hf (z) (hz : z ∈ W) := (hs z (hb (hW hz))).sub hD
  apply (Classes.card_or (x:=e) (y:=3*e) _ _ ht ?_ ?_).trans_eq (by ring)
  · intro E hE he
    have hp' : 2*M^9204*Z^8 ≤ Classes.prodP ps D :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz'.le hg _) (by positivity)).trans (hp D hd)
    exact rising_cost r (h.direct.mono (hE.trans (hW.trans hb))) hz h₄ hp'
      (fun z hz => hf z (hE hz)) he
  · intro E hE he
    exact level_cost r (h.mono (hE.trans (hW.trans hb))) hz hh (hp D hd)
      (fun z hz => hf z (hE hz)) he
end Erdos89.Small

end
end
