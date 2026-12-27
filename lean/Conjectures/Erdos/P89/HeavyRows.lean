import Mathlib
import Conjectures.Erdos.P89.LocalDigits

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- HeavyRows -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

structure Stage (P : Finset ℂ) (C H R Y J N K Q Z : ℝ) : Prop extends Regular P C H where
  base : 1024 ≤ Y
  broad : 256 ≤ Q
  small : 1 ≤ R
  density : R ≤ Y
  rows : Y^110 ≤ J
  tests : J*K ≤ N
  units : J^2*1024*Y ≤ Z
  sides : 4*R*J ≤ Z
  room : K^2 ≤ H
  cap : K ≤ P.card
  cut : Y^100 ≤ H
  law : RectLaw P H N (2*R*Q^2) (scale P C/Y)

namespace Stage
variable (a : Stage P C H R Y J N K Q Z)
include a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem yp : 0 < Y := by linarith [a.base]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rp : 0 < R := by linarith [a.small]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem qp : 0 < Q := by linarith [a.broad]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem nn : 0 ≤ scale P C := scale_nn P a.pos
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem np : 0 < (P.card:ℝ) := Nat.cast_pos.mpr a.nonempty
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem yp₁ : 1 ≤ Y := by linarith [a.base]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem toJ {n : ℕ} (hn : n ≤ 110) : Y^n ≤ J :=
  (pow_le_pow_right₀ a.yp₁ hn).trans a.rows

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem large : 1 ≤ J := by simpa using a.toJ (n := 0) (by decide)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem jp : 0 < J := one_pos.trans_le a.large
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem zp : 0 < Z := by have := a.yp; have := a.jp; exact lt_of_lt_of_le (by positivity) a.units

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem spend (hi : (I.card:ℝ) ≤ J) :
    (I.card:ℝ)^2 * threshold P C Z ≤ scale P C/Y := by
  have hz := a.zp
  have hp := a.yp
  have h : (I.card:ℝ)^2 * 1024 * Y ≤ Z := by apply le_trans _ a.units; gcongr
  rw [threshold,← div_eq_mul_inv,div_mul_eq_mul_div,← mul_div_assoc,
    div_le_div_iff₀ hz hp]
  linarith only [mul_le_mul_of_nonneg_right h a.nn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sum_ok (hi : (I.card:ℝ) ≤ J)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, ((F i).card : ℝ)) :
    (P.card:ℝ)^2 * Q^2 ≤ 2*R*Q^2 * (∑ i ∈ I, ((F i).card : ℝ)) -
      (2*R*Q^2) * I.card * (2*(P.card:ℝ)^2 / Z) := by
  have hr := a.rp
  have hi' : 4*R*I.card ≤ Z := (mul_le_mul_of_nonneg_left hi (by positivity)).trans a.sides
  have hq := a.qp
  have hz := a.zp
  have hl : (2*R*Q^2)*I.card*(2*(P.card:ℝ)^2 / Z) ≤ (P.card:ℝ)^2 * Q^2 := by
    rw [← mul_div_assoc,div_le_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_right hi' (show 0 ≤ (P.card:ℝ)^2 * Q^2 by positivity)]
  linarith only [hl,mul_le_mul_of_nonneg_right hs (sq_nonneg Q)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem select (h : Room K Z B) (hi : (I.card:ℝ) ≤ J)
    (ho : (I : Set α).PairwiseDisjoint fun i => X i ×ˢ X' i)
    (hu : ∀ i ∈ I, X i ⊆ P) (hv : ∀ i ∈ I, X' i ⊆ P)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, (((X i).card : ℝ) * (X' i).card)) :
    ∃ i ∈ I, Bed P (X i) (X' i) I (fun i => X i ×ˢ X' i) C H K Q Z := by
  have hr := a.rp
  have hq := a.qp
  have hn := a.nn
  have hz := a.zp
  have hk := h.kpos
  have hp := a.np
  obtain ⟨i,hi,hb,he⟩ := a.law.select ho (fun _ hx => product_subset_product (hu _ hx) (hv _ hx))
    (by unfold threshold; positivity) hk.le (by positivity) (by positivity) (a.spend hi)
    ((mul_le_mul_of_nonneg_right hi hk.le).trans a.tests)
    (by positivity) (a.sum_ok hi (by simpa only [card_product,Nat.cast_mul] using hs))
  rw [card_product,Nat.cast_mul,div_le_iff₀ hz] at hb
  refine ⟨i,hi,a.toRegular,hu i hi,hv i hi,h.base,a.broad,?_,?_,a.room,a.cap,he⟩
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hb,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (hv i hi))) (show 0 ≤ Z*(X i).card by positivity)]
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hb,mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (hu i hi))) (show 0 ≤ Z*(X' i).card by positivity)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem compare (ht : Tiled D N) (hd : D ⊆ P ×ˢ P) (hs : (P.card:ℝ)^2 ≤ R*D.card) :
    Many P H (scale P C/Y) D D := by
  apply a.law D hd ht
  apply hs.trans
  have hr := a.rp
  have hq : 1 ≤ Q^2 := one_le_pow₀ (by linarith [a.broad])
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hr,mul_le_mul_of_nonneg_left hq hr.le]) (Nat.cast_nonneg _)

end Stage

end Erdos89.Local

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem restrict_bed (a : Bed P U V I G C H K Q Z) {G' : α → Finset Segment}
    (h : ∀ i ∈ I, ∀ z ∈ all P, z.1 ∈ U ×ˢ V → z.2 ∈ G i → z.2 ∈ G' i) :
    Bed P U V I G' C H K Q Z := by
  refine {a with tests := ?_}
  intro D hd ht hs
  obtain ⟨i,hi,A,ha,h₁,h₂,he⟩ := a.tests D hd ht hs
  exact ⟨i,hi,A,ha,h₁,fun _ hz => h i hi _ (ha.direct.all hz) (hd (h₁ _ hz)) (h₂ _ hz),he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def FixedFirst (P U V : Finset ℂ) (F : StableField) (I : Finset α)
    (G : α → Finset Segment) (M : ℝ) : Prop :=
  ∃ (p : Place F.K) (b : Bool) (X : Axis P F b),
    M^50 ≤ (prime p:ℝ) ∧ X.Normal p U V ∧
    (∀ x ∈ U, ∀ y ∈ U, X.residue p x = X.residue p y) ∧
    ∀ i ∈ I, ∃ Y : Axis P F b, ∀ z ∈ all P, z.1 ∈ U ×ˢ V → z.2 ∈ G i →
      val p (Y.delta z.2) = 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem FixedFirst.impossible (a : Bed P U V I G C H K Q Z) (r : Reserves K Z B M k m)
    (f : FixedFirst P U V F I G M) : False := by
  obtain ⟨p,b,X,hp,hx,hc,ht⟩ := f
  have : ∀ i, ∃ Y : Axis P F b, i ∈ I → ∀ z ∈ all P, z.1 ∈ U ×ˢ V → z.2 ∈ G i →
      val p (Y.delta z.2) = 1 := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨Y,hy⟩ := ht i hi
      exact ⟨Y,fun _ => hy⟩
    exact ⟨X,fun h => (hi h).elim⟩
  choose Y hy using this
  let G' := fun i => (G i).filter fun s => val p ((Y i).delta s) = 1
  have a' : Bed P U V I G' C H K Q Z := restrict_bed a
    (fun i hi z hz hu hv => mem_filter.mpr ⟨hv,hy i hi z hz hu hv⟩)
  exact hp.not_gt (hx.characteristic a' r hc
    (fun i _ => ⟨Y i,fun _ hs => (mem_filter.mp hs).2⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem small_family {R Y J N : ℝ} {L T : α → Finset ℂ}
    (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hi : (I.card:ℝ) ≤ J)
    (ho : (I : Set α).PairwiseDisjoint fun i => L i ×ˢ T i)
    (hu : ∀ i ∈ I, L i ⊆ P) (hv : ∀ i ∈ I, T i ⊆ P)
    (hf : ∀ i ∈ I, FixedFirst P (L i) (T i) F I (fun j => L j ×ˢ T j) M) :
    R * ∑ i ∈ I, (((L i).card : ℝ) * (T i).card) < (P.card:ℝ)^2 := by
  by_contra! h
  obtain ⟨i,hi,b⟩ := a.select r.toRoom hi ho hu hv h
  exact (hf _ hi).impossible b r

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem one_mark (r : Regular P C H) (a : Good P H A) (he : D ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D) (f : Segment → ι)
    (hf : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w → f (left z) = f (left w))
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hc : ∀ i, ((bin D f i).card:ℝ) * Z^8 ≤ (P.card:ℝ)^2) :
    (A.card:ℝ) ≤ scale P C / Z := by
  have hp : 0 < Z := by linarith
  have hr : 1 ≤ Z := by linarith
  have hn := scale_nn P r.pos
  have hs : 2 / Z^2 ≤ 1 := (div_le_one (by positivity)).mpr
    ((by linarith : 2 ≤ Z).trans (le_self_pow₀ hr (by decide)))
  refine (marked_cost r.sparse r.pos r.nonempty r.size a.all a.mid he hl f ?_
    (by positivity) hs).trans ?_
  · intro g hg
    have hcnt : (marked A f g).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨z,hz,ez,rfl⟩ := marked_iff.mp hi
      obtain ⟨w,hw,ew,rfl⟩ := marked_iff.mp hj
      exact hf _ hz _ hw (ez.trans ew.symm)
    refine (sum_le_card_nsmul _ _ (((2:ℝ)/Z^2)^2 * P.card) ?_).trans ?_
    · intro i _
      have h₁ : √((bin D f i).card:ℝ) ≤ P.card / Z^4 := by
        refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
        rw [div_pow,← pow_mul,le_div_iff₀ (by positivity)]
        exact hc i
      have h₂ : (P.card:ℝ)/H ≤ P.card/Z^4 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hh
      rw [weight,div_pow,← pow_mul,div_mul_eq_mul_div,mul_div_assoc,show 2*2 = (4:ℕ) by rfl]
      linarith only [h₁,h₂,show 0 ≤ (P.card:ℝ) / Z^4 by positivity]
    · rw [nsmul_eq_mul]
      exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hcnt)
  · rw [← mul_div_assoc,div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hp]
    have he' : 64*Z ≤ Z^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right he' hn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem single_part (r : Regular P C H) (a : Good P H A) (he : D ⊆ P ×ˢ P)
    (hl : ∀ z ∈ A, left z ∈ D)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (hc : (D.card:ℝ) * Z^8 ≤ (P.card:ℝ)^2) :
    (A.card:ℝ) ≤ scale P C / Z := by
  apply one_mark r a he hl (fun _ => ()) (by intros; rfl) hz hh
  intro i
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ D)))
    (by positivity)).trans hc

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

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rare_cost [AddCommGroup ι] (r : Regular P C H) (a : Good P H A)
    (hz : 1024 ≤ Z) (hh : Z^4 ≤ H)
    (f : ℂ → ι) (hl : ∀ z ∈ A, ¬weighty P f (Z^8) z.1.1)
    (hf : ∀ z ∈ A, ∀ w ∈ A, ofPair z = ofPair w →
      f z.2.1 - f z.1.1 = f w.2.1 - f w.1.1) :
    (A.card:ℝ) ≤ scale P C / Z := by
  let U := P.filter fun x => ¬weighty P f (Z^8) x
  have hs : ∀ z ∈ A, left z ∈ U ×ˢ P := by
    intro z h
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (a.all h)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_offDiag.mp h₁).1,hl _ h⟩,
      (mem_offDiag.mp h₂).1⟩
  have hp : 0 < Z := by linarith
  apply one_mark r a (product_subset_product (filter_subset _ _) Subset.rfl) hs
    (fun p => f p.2 - f p.1) hf hz hh
  intro i
  rw [← le_div_iff₀ (by positivity : 0 < Z^8)]
  rw [sq,mul_div_assoc]
  apply Spatial.count_by (I := P) (f := Prod.snd) _ le_rfl (by positivity)
  · intro B hb he
    rcases B.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp only [card_empty,Nat.cast_zero]; positivity
    have h₁ : ¬weighty P f (Z^8) x.1 :=
      (mem_filter.mp (mem_product.mp (mem_filter.mp (hb hx)).1).1).2
    unfold weighty loads at h₁
    apply le_trans _ ((le_div_iff₀ (by positivity)).mpr (le_of_not_ge h₁))
    apply Nat.cast_le.mpr
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro y hy
      obtain ⟨h',hf'⟩ := mem_filter.mp (hb hy)
      refine mem_filter.mpr ⟨(mem_filter.mp (mem_product.mp h').1).1,?_⟩
      have hh : f y.2 - f y.1 = f x.2 - f x.1 :=
        hf'.trans (mem_filter.mp (hb hx)).2.symm
      rw [show y.2 = x.2 from he _ hy _ hx] at hh
      exact sub_right_inj.mp hh
    · exact fun _ ha _ hb h => Prod.ext h (he _ ha _ hb)
  · exact fun _ hx => (mem_product.mp (mem_filter.mp hx).1).2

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

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

structure Separate (P : Finset ℂ) (I : Finset α) (U V : α → Finset ℂ) : Prop where
  sub : ∀ i ∈ I, U i ⊆ P
  sub' : ∀ i ∈ I, V i ⊆ P
  disj : (I : Set α).PairwiseDisjoint U
  key : ∀ i ∈ I, ∀ j ∈ I, ∀ z ∈ all P, z.1 ∈ U i ×ˢ V i → z.2 ∈ U j ×ˢ V j → i = j

namespace Separate
variable (a : Stage P C H R Y J N K Q Z) (h : Separate P I X X')
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sum : ∑ i ∈ I, ((X i).card : ℝ) ≤ P.card := by
  rw [← Nat.cast_sum,← card_biUnion h.disj]
  exact Nat.cast_le.mpr (card_le_card (biUnion_subset.mpr h.sub))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem trim {I' : Finset α} (hi : I' ⊆ I) {W : α → Finset ℂ} (hw : ∀ i ∈ I', W i ⊆ X i) :
    Separate P I' W X' where
  sub i h := (hw i h).trans (Separate.sub (by assumption) i (hi h))
  sub' i ht := h.sub' i (hi ht)
  disj := fun _ ha _ hb he => (h.disj (hi ha) (hi hb) he).mono (hw _ ha) (hw _ hb)
  key i ha j hb z hz hs ht := h.key _ (hi ha) _ (hi hb) z hz
    (product_subset_product (hw i ha) Subset.rfl hs)
    (product_subset_product (hw j hb) Subset.rfl ht)

include a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem collect (hi : (I.card:ℝ) ≤ N)
    (hs : (P.card:ℝ)^2 ≤ R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card)) :
    ∃ A : Finset Comparison, Both P H A ∧
    (∀ z ∈ A, ∃ i ∈ I, z.1 ∈ X i ×ˢ X' i ∧ z.2 ∈ X i ×ˢ X' i) ∧
    scale P C / Y < A.card := by
  let F := fun i => X i ×ˢ X' i
  have ho : (I:Set α).PairwiseDisjoint F := fun _ hx _ hy he =>
    disjoint_product.mpr (Or.inl (h.disj hx hy he))
  have ht : Tiled (I.biUnion F) N :=
    (Tiled.biUnion ho (fun _ _ => Tiled.rect _ _)).mono (by simpa using hi)
  obtain ⟨A,ha,h₁,h₂,he⟩ := a.compare ht (biUnion_subset.mpr
    (fun _ hx => product_subset_product (h.sub _ hx) (h.sub' _ hx)))
    (by rw [card_biUnion ho,Nat.cast_sum];simpa only [F,card_product,Nat.cast_mul] using hs)
  refine ⟨A,ha,?_,he⟩
  intro z hz
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (h₁ _ hz)
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp (h₂ _ hz)
  have he := h.key _ hi _ hj _ (ha.direct.all hz) hx hy
  subst j
  exact ⟨i,hi,hx,hy⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem light (hi : (I.card:ℝ) ≤ N)
    (hl : ∀ i ∈ I, ((X i).card:ℝ)*Y^8 ≤ P.card) :
    R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) < (P.card:ℝ)^2 := by
  by_contra! hs
  obtain ⟨A,ha,hb,he⟩ := h.collect a hi hs
  let D := I.biUnion fun i => X i ×ˢ X i
  apply he.not_ge
  have hy := a.yp
  refine single_part a.toRegular ha.direct (D := D) (biUnion_subset.mpr
    fun _ hx => product_subset_product (h.sub _ hx) (h.sub _ hx)) ?_ a.base
    ((pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) ?_
  · intro z hz
    obtain ⟨i,hi,h₁,h₂⟩ := hb _ hz
    exact mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨(mem_product.mp h₁).1,(mem_product.mp h₂).1⟩⟩
  · apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity))
    rw [Nat.cast_sum,sum_mul,sq]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.sum (Nat.cast_nonneg P.card))
    rw [sum_mul]
    apply sum_le_sum
    intro i h'
    rw [card_product,Nat.cast_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl _ h') (Nat.cast_nonneg _)

end Separate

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

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Stage.budget (a : Stage P C H R Y J N K Q Z) (h : Room K Z B) : J ≤ N := by
  have hk : 1 ≤ K := by linarith [h.ble,h.top]
  exact (le_mul_of_one_le_right a.jp.le hk).trans a.tests

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rare_sum [AddCommGroup ι] (a : Stage P C H R Y J N K Q Z)
    (h : Separate P I X X') (hi : (I.card:ℝ) ≤ N) (hi' : (I.card:ℝ) ≤ Y^8)
    (f : α → ℂ → ι)
    (hl : ∀ i ∈ I, ∀ x ∈ X i, ¬weighty P (f i) (Y^80) x)
    (hf : ∀ i ∈ I, ∃ m : Motion → ι, ∀ z ∈ all P, z.1 ∈ X i ×ˢ X' i →
      z.2 ∈ X i ×ˢ X' i → f i z.2.1 - f i z.1.1 = m (ofPair z)) :
    R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) < (P.card:ℝ)^2 := by
  by_contra! hs
  obtain ⟨A,ha,hb,he⟩ := h.collect a hi hs
  have hp := a.yp
  have hn := a.nn
  have hz : 1024 ≤ Y^10 := a.base.trans (le_self_pow₀ a.yp₁ (by decide))
  apply he.not_ge
  have hh : (I.card:ℝ)*(scale P C/Y^10) ≤ scale P C/Y := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    have : (I.card:ℝ) * Y ≤ Y^10 :=
      (mul_le_mul_of_nonneg_right hi' hp.le).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ a.yp₁ (by decide))
    linarith only [mul_le_mul_of_nonneg_right this hn]
  apply le_trans _ hh
  apply cover_cost (fun i z => z.1 ∈ X i ×ˢ X' i ∧ z.2 ∈ X i ×ˢ X' i) hb
  intro i hm D hd hc
  obtain ⟨u,hu⟩ := hf _ hm
  apply rare_cost a.toRegular (ha.direct.mono hd) hz
    (by rw [← pow_mul]; exact (pow_le_pow_right₀ a.yp₁ (by decide)).trans a.cut) (f i)
  · rw [← pow_mul]
    exact fun _ hx => hl _ hm _ (mem_product.mp (hc _ hx).1).1
  · intro z hz w hw hh'
    rw [hu _ (ha.direct.all (hd hz)) (hc _ hz).1 (hc _ hz).2,
      hu _ (ha.direct.all (hd hw)) (hc _ hw).1 (hc _ hw).2,hh']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Separate.reduce [AddCommGroup ι] (a : Stage P C H R Y J N K Q Z)
    (h : Separate P I X X') (hi : (I.card:ℝ) ≤ N) (f : α → ℂ → ι)
    (hf : ∀ i ∈ I, ∃ m : Motion → ι, ∀ z ∈ all P, z.1 ∈ X i ×ˢ X' i →
      z.2 ∈ X i ×ˢ X' i → f i z.2.1 - f i z.1.1 = m (ofPair z)) :
    ∃ I' ⊆ I, (I'.card:ℝ) ≤ Y^8 ∧
      R * ∑ i ∈ I, (((X i).card:ℝ) * (X' i).card) ≤
      R * (∑ i ∈ I', (((X i).filter (weighty P (f i) (Y^80))).card:ℝ) * (X' i).card)
        + 2*(P.card:ℝ)^2 := by
  let I' := I.filter fun i => (P.card:ℝ) ≤ (X i).card * Y^8
  have hs : I' ⊆ I := filter_subset _ _
  have hp := a.yp
  have hn := a.np
  have h' : Separate P I' X X' := h.trim hs (fun _ _ => Subset.rfl)
  have hc : (I'.card:ℝ) ≤ Y^8 := by
    apply le_of_mul_le_mul_right _ hn
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (fun i (hi : i ∈ I') => (mem_filter.mp hi).2))
    rw [← sum_mul,mul_comm (Y^8)]
    exact mul_le_mul_of_nonneg_right h'.sum (by positivity)
  have h₁ := (h.trim (show I \ I' ⊆ I from sdiff_subset) (fun _ _ => Subset.rfl)).light a
    ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hi) (by
      intro i hx
      obtain ⟨hu,hv⟩ := mem_sdiff.mp hx
      exact le_of_not_ge (fun hc => hv (mem_filter.mpr ⟨hu,hc⟩)))
  let D := fun i => (X i).filter fun x => ¬ weighty P (f i) (Y^80) x
  have hd : ∀ i, D i ⊆ X i := fun _ => filter_subset _ _
  have h₂ := rare_sum a (h.trim hs (fun _ _ => hd _))
    ((Nat.cast_le.mpr (card_le_card hs)).trans hi) hc f (fun _ _ _ hx => (mem_filter.mp hx).2)
    (fun i hi => by
      obtain ⟨u,hu⟩ := hf _ (hs hi)
      exact ⟨u,fun z hz hu' hv' => hu _ hz (product_subset_product (hd _) Subset.rfl hu')
        (product_subset_product (hd _) Subset.rfl hv')⟩)
  refine ⟨I',hs,hc,?_⟩
  have he : (∑ i ∈ I', (((X i).filter (weighty P (f i) (Y^80))).card:ℝ)*(X' i).card) +
      (∑ i ∈ I', ((D i).card:ℝ)*(X' i).card) =
      ∑ i ∈ I', ((X i).card:ℝ)*(X' i).card := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun _ _ => ?_
    rw [← add_mul,← Nat.cast_add,card_filter_add_card_filter_not]
  have ht := sum_sdiff (f := fun i => ((X i).card:ℝ)*(X' i).card) hs
  linarith only [h₁,h₂,congrArg (R * ·) ht,congrArg (R * ·) he]

end Erdos89.Local

end
end


/- ExteriorBound -/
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

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

namespace Axis
variable (X : Axis P F b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def shell (p : Place F.K) (x : ℂ) := (val p (X.atPt x)).log

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shell_val (hx : 1 < val p (X.atPt x)) :
    val p (X.atPt x) = WithZero.exp (X.shell p x) :=
  (WithZero.exp_log (zero_lt_one.trans hx).ne').symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem outer {s : Segment} (h₁ : 1 < val p (X.atPt s.1)) (h₂ : val p (X.atPt s.2) ≤ 1) :
    val p (X.delta s) = val p (X.atPt s.1) :=
  (val p).map_sub_eq_of_lt_right (h₂.trans_lt h₁)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem outer_mark (hz : z ∈ all P) (h₁ : 1 < val p (X.atPt z.1.1))
    (h₂ : val p (X.atPt z.1.2) ≤ 1) (h₃ : 1 < val p (X.atPt z.2.1))
    (h₄ : val p (X.atPt z.2.2) ≤ 1) :
    X.shell p z.2.1 - X.shell p z.1.1 = (val p (X.coeff X (ofPair z))).log := by
  have he : X.delta z.2 = X.coeff X (ofPair z) * X.delta z.1 :=
    X.moved (o := false) X hz
  have hh := congrArg (val p) he
  rw [map_mul,X.outer h₁ h₂,X.outer h₃ h₄] at hh
  have hn : val p (X.coeff X (ofPair z)) ≠ 0 :=
    (val p).ne_zero_iff.mpr (X.slope_ne (o := false) X hz)
  rw [shell,shell,hh,WithZero.log_mul hn (zero_lt_one.trans h₁).ne',add_sub_cancel_right]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem constant_outer (hu : U.Nonempty) (hu' : ∀ x ∈ U, 1 < val p (X.atPt x))
    (hv : X.inside p V) (hc : ∀ x ∈ U, X.shell p x = q) :
    ∃ W : Axis P F b, W.Normal p V U ∧ ∀ x ∈ V, ∀ y ∈ V, W.residue p x = W.residue p y := by
  obtain ⟨x,hx⟩ := hu
  have hp := hu' x hx
  have hp' := zero_lt_one.trans hp
  have hn : X.atPt x ≠ 0 := (val p).ne_zero_iff.mp hp'.ne'
  let W := X.adjust (X.atPt x)⁻¹ 0 (inv_ne_zero hn)
  have hc' (y) (hy : y ∈ U) : val p (X.atPt y) = val p (X.atPt x) := by
    rw [X.shell_val (hu' _ hy),X.shell_val hp,hc _ hx,hc _ hy]
  have h₁ (y) (hy : y ∈ V) : val p (W.atPt y) < 1 := by
    change val p ((X.atPt x)⁻¹*X.atPt y + 0) < 1
    rw [add_zero,map_mul,map_inv₀,inv_mul_lt_iff₀ hp',mul_one]
    exact (hv y hy).trans_lt hp
  have h₂ (y) (hy : y ∈ U) : val p (W.atPt y) = 1 := by
    change val p ((X.atPt x)⁻¹*X.atPt y + 0) = 1
    rw [add_zero,map_mul,map_inv₀,hc' _ hy,inv_mul_cancel₀ hp'.ne']
  refine ⟨W,⟨?_,?_⟩,?_⟩
  · intro y hy
    exact (mem_union.mp hy).elim (fun h => (h₁ y h).le) (fun h => (h₂ y h).le)
  · intro s hs
    obtain ⟨ha,hb⟩ := mem_product.mp hs
    exact ((val p).map_sub_eq_of_lt_left ((h₁ _ ha).trans_eq (h₂ _ hb).symm)).trans (h₂ _ hb)
  · intro y hy z hz
    exact ((red_zero_iff (h₁ _ hy).le).mpr (h₁ _ hy)).trans
      ((red_zero_iff (h₁ _ hz).le).mpr (h₁ _ hz)).symm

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

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

structure Exterior (P : Finset ℂ) (F : StableField) (I : Finset α)
    (U V : α → Finset ℂ) (M : ℝ) : Prop where
  sep : Separate P I U V
  out : ∀ i ∈ I, ∃ (p : Place F.K) (b : Bool) (X : Axis P F b),
    M^50 ≤ (prime p:ℝ) ∧ (∀ x ∈ U i, 1 < val p (X.atPt x)) ∧ X.inside p (V i)

variable {ι : Type*} [DecidableEq ι] {f : α → ℂ → ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shell_split (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (s : Separate P I U' V') (hi : (I.card:ℝ) ≤ Y^8)
    (hb : ∀ i ∈ I, (((U' i).image (f i)).card : ℝ) ≤ Y^80)
    (hf : ∀ i ∈ I, ∃ (p : Place F.K) (b : Bool), M^50 ≤ (prime p:ℝ) ∧
      ∀ j ∈ (U' i).image (f i), ∃ X : Axis P F b,
      X.Normal p (V' i) ((U' i).filter (fun x => f i x = j)) ∧
      ∀ x ∈ V' i, ∀ y ∈ V' i, X.residue p x = X.residue p y) :
    R * ∑ i ∈ I, (((U' i).card:ℝ)*(V' i).card) < (P.card:ℝ)^2 := by
  let T := fun i => (U' i).image (f i)
  let L := I.sigma (α := fun _ => ι) T
  let W := fun j : (Σ _ : α, ι) => (U' j.1).filter (fun x => f j.1 x = j.2)
  let D := fun j : (Σ _ : α, ι) => V' j.1
  have hc : (L.card : ℝ) ≤ J := by
    rw [show L.card = ∑ i ∈ I, (T i).card from card_sigma _ _,Nat.cast_sum]
    apply le_trans (sum_le_card_nsmul _ _ _ hb)
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ Y^80)).trans
      (by rw [← pow_add]; exact a.toJ (by decide))
  have hw : ∀ j, W j ⊆ U' j.1 := fun _ => filter_subset _ _
  have ho : (L:Set (Σ _ : α, ι)).PairwiseDisjoint W := by
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj hne
    by_cases h : i = j
    · subst j
      apply disjoint_left.mpr
      intro u hx hy
      have hxy : x = y := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
      exact hne (by rw [hxy])
    · exact (s.disj (mem_sigma.mp hi).1 (mem_sigma.mp hj).1 h).mono (hw _) (hw _)
  have h₁ : ∀ j ∈ L, W j ⊆ P :=
    fun j hj => (hw j).trans (s.sub _ (mem_sigma.mp hj).1)
  have h₂ : ∀ j ∈ L, D j ⊆ P := fun j hj => s.sub' _ (mem_sigma.mp hj).1
  have he : (∑ j ∈ L, ((D j).card:ℝ)*(W j).card) =
      ∑ i ∈ I, ((U' i).card:ℝ)*(V' i).card := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro i _
    dsimp only [D,W,T]
    rw [← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
      filter_true_of_mem (fun _ hx => mem_image_of_mem _ hx),mul_comm]
  rw [← he]
  apply small_family (F := F) a r hc (fun _ hx _ hy he =>
    disjoint_product.mpr (Or.inr (ho hx hy he))) h₂ h₁
  intro i hi
  obtain ⟨p,b,hp,hh⟩ := hf _ (mem_sigma.mp hi).1
  obtain ⟨X,hx,hc⟩ := hh _ (mem_sigma.mp hi).2
  refine ⟨p,b,X,hp,hx,hc,?_⟩
  intro j hj
  by_cases he : i.1 = j.1
  · obtain ⟨A,ha,_⟩ := hh _ (he.symm ▸ (mem_sigma.mp hj).2 :
      j.2 ∈ (U' i.1).image (f i.1))
    refine ⟨A,fun _ _ _ ht => ha.cut _ ?_⟩
    change _ ∈ (V' j.1) ×ˢ (U' j.1).filter (fun x => f j.1 x = j.2) at ht
    rw [← he] at ht
    exact ht
  · refine ⟨X,fun z hz hu hv => (he ?_).elim⟩
    apply s.key _ (mem_sigma.mp hi).1 _ (mem_sigma.mp hj).1 _ (backwards_mem hz)
    · exact mem_product.mpr ⟨hw _ (mem_product.mp hu).2,(mem_product.mp hu).1⟩
    · exact mem_product.mpr ⟨hw _ (mem_product.mp hv).2,(mem_product.mp hv).1⟩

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

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Exterior.area (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (h : Exterior P F I U' V' M) (hi : (I.card:ℝ) ≤ N) :
    R * ∑ i ∈ I, (((U' i).card:ℝ)*(V' i).card) < 3 * (P.card:ℝ)^2 := by
  have hr : ∀ i ∈ I, ∃ f : ℂ → ℤ,
      (∃ m : Motion → ℤ, ∀ z ∈ all P, z.1 ∈ U' i ×ˢ V' i → z.2 ∈ U' i ×ˢ V' i →
        f z.2.1 - f z.1.1 = m (ofPair z)) ∧
      ∃ (p : Place F.K) (b : Bool), M^50 ≤ (prime p:ℝ) ∧
        ∀ W ⊆ U' i, W.Nonempty → (∀ x ∈ W, ∀ y ∈ W, f x = f y) →
        ∃ X : Axis P F b, X.Normal p (V' i) W ∧
          ∀ x ∈ V' i, ∀ y ∈ V' i, X.residue p x = X.residue p y := by
    intro i hi
    obtain ⟨p,b,X,hp,hu,hv⟩ := h.out i hi
    refine ⟨X.shell p,⟨fun g => (val p (X.coeff X g)).log,?_⟩,p,b,hp,?_⟩
    · intro z hz h₁ h₂
      exact X.outer_mark hz (hu _ (mem_product.mp h₁).1) (hv _ (mem_product.mp h₁).2)
        (hu _ (mem_product.mp h₂).1) (hv _ (mem_product.mp h₂).2)
    · intro W hw hn he
      obtain ⟨x,hx⟩ := hn
      exact X.constant_outer ⟨x,hx⟩ (fun _ hy => hu _ (hw hy)) hv (fun y hy => he y hy x hx)
  choose! f hf hs using hr
  obtain ⟨L,hl,hc,he⟩ := h.sep.reduce a hi f hf
  let D := fun i => (U' i).filter (weighty P (f i) (Y^80))
  have hd (i) : D i ⊆ U' i := filter_subset _ _
  have H₁ := h.sep.trim hl (fun i _ => hd i)
  have h₂ : ∀ i ∈ L, (((D i).image (f i)).card:ℝ) ≤ Y^80 := by
    intro i hx
    apply le_trans _ (occupied_card a.nonempty (f i) (pow_nonneg a.yp.le 80))
    apply Nat.cast_le.mpr
    refine card_le_card (image_subset_iff.mpr (fun x hx' => ?_))
    exact (mem_filter.mp hx').2.mem (h.sep.sub i (hl hx) (hd _ hx'))
  have hh : R * ∑ i ∈ L, ((D i).card:ℝ)*(V' i).card < (P.card:ℝ)^2 := by
    apply shell_split a r H₁ hc h₂
    intro i hi
    obtain ⟨p,b,hp,hx⟩ := hs _ (hl hi)
    refine ⟨p,b,hp,?_⟩
    intro j hj
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hj
    exact hx _ ((filter_subset _ _).trans (hd _)) ⟨x,mem_filter.mpr ⟨hx',rfl⟩⟩
      (fun _ hy _ hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  apply he.trans_lt
  change R * ∑ i ∈ L, ((D i).card:ℝ)*(V' i).card + 2*(P.card:ℝ)^2 < _
  linarith only [hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem isolated_area (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (X : Axis P F b) (hp : M^50 ≤ (prime p:ℝ)) (hu : U ⊆ P) (hv : V ⊆ P)
    (hu' : ∀ x ∈ U, 1 < val p (X.atPt x)) (hv' : X.inside p V) :
    R * (U.card:ℝ) * V.card < 3*(P.card:ℝ)^2 := by
  have h : Exterior P F {()} (fun _ => U) (fun _ => V) M :=
    ⟨⟨fun _ _ => hu,fun _ _ => hv,
      fun _ _ _ _ h => (h (Subsingleton.elim _ _)).elim,fun _ _ _ _ _ _ _ _ =>
        Subsingleton.elim _ _⟩,
      fun _ _ => ⟨p,b,X,hp,hu',hv'⟩⟩
  have hh := h.area a r (by simpa using a.large.trans (a.budget r.toRoom))
  simpa [mul_assoc] using hh

end Erdos89.FinitePlace

end
end


/- EveryPlace -/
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

variable {α : Type*} [DecidableEq α] {I : Finset α} {G : α → Finset Segment}
    {C H K Q Z B M : ℝ} {m : ℕ}

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

namespace Axis

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def interior (X : Axis P F b) (p : Place F.K) (U : Finset ℂ) :=
  U.filter fun x => val p (X.atPt x) ≤ 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inside_interior (X : Axis P F b) (p : Place F.K) (U : Finset ℂ) :
    X.inside p (X.interior p U) := fun _ hx => (mem_filter.mp hx).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem outside {X : Axis P F b} (hx : x ∈ U \ X.interior p U) : 1 < val p (X.atPt x) :=
  lt_of_not_ge fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inside.unit {X : Axis P F b} (h : X.inside p U) {s : Segment}
    (ha : s.1 ∈ U) (hb : s.2 ∈ U) (he : X.residue p s.1 ≠ X.residue p s.2) :
    val p (X.delta s) = 1 := by
  apply le_antisymm ((Valuation.map_sub _ _ _).trans (max_le (h _ hb) (h _ ha)))
  exact le_of_not_gt fun hc => he (((red_iff (h _ hb) (h _ ha)).mpr hc).symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def radius (X : Axis P F b) (p : Place F.K) (s : Segment) := val p (X.delta s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem scale_to (X : Axis P F b) (p : Place F.K) {s : Segment}
    (hs : 0 < X.radius p s) :
    ∃ Z : Axis P F b,
      (∀ x, val p (Z.atPt x) ≤ 1 ↔ X.radius p (s.1,x) ≤ X.radius p s) ∧
      ∀ t, val p (Z.delta t) < 1 ↔ X.radius p t < X.radius p s := by
  have hn := (val p).ne_zero_iff.mp (show val p (X.delta s) ≠ 0 from hs.ne')
  let u := (X.delta s)⁻¹
  let Z := X.adjust u (-(u * X.atPt s.1)) (inv_ne_zero hn)
  refine ⟨Z,?_,?_⟩
  · intro x
    change val p (u * _ + - _) ≤ 1 ↔ _
    rw [← sub_eq_add_neg,← mul_sub,map_mul]
    change (val p (X.delta s)⁻¹ * X.radius p (s.1,x) ≤ 1) ↔ _
    rw [map_inv₀,inv_mul_le_iff₀ (show 0 < val p (X.delta s) from hs),mul_one]
    rfl
  · intro t
    change val p ((u*_ + _) - (u*_ + _)) < 1 ↔ _
    rw [add_sub_add_right_eq_sub,← mul_sub,map_mul]
    change (val p (X.delta s)⁻¹ * X.radius p t < 1) ↔ _
    rw [map_inv₀,inv_mul_lt_iff₀ (show 0 < val p (X.delta s) from hs),mul_one]
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem large_pair {r : ℝ} (X : Axis P F b) (p : Place F.K)
    (hu : U ⊆ P) (hr : 1 < r) (hc : r ≤ U.card) :
    ∃ s ∈ U ×ˢ U, 0 < X.radius p s ∧ ∀ t ∈ U ×ˢ U, X.radius p t ≤ X.radius p s := by
  have hh : 1 < U.card := by exact_mod_cast (hr.trans_le hc)
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hh
  have ht : (x,y) ∈ U ×ˢ U := mem_product.mpr ⟨hx,hy⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image _ (X.radius p) ⟨_,ht⟩
  refine ⟨s,hs,lt_of_lt_of_le ?_ (hmax _ ht),hmax⟩
  exact lt_of_le_of_ne zero_le ((val p).ne_zero_iff.mpr (X.delta_ne
    (mem_offDiag.mpr ⟨hu hx,hu hy,hne⟩ : (x,y) ∈ P.offDiag))).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ball {r : ℝ} (X : Axis P F b) (p : Place F.K)
    (hu : U ⊆ P) (hr : 1 < r) (hc : r ≤ U.card) :
    ∃ Z : Axis P F b, r ≤ (Z.interior p U).card ∧
      ∀ i, Erdos89.freq (Z.interior p U) (Z.residue p) i < r := by
  let good := fun s => 0 < X.radius p s ∧
    r ≤ ((U.filter fun x => X.radius p (s.1,x) ≤ X.radius p s).card : ℝ)
  have hn : ((U ×ˢ U).filter good).Nonempty := by
    obtain ⟨s,hs,hp,hmax⟩ := X.large_pair p hu hr hc
    refine ⟨s,mem_filter.mpr ⟨hs,hp,?_⟩⟩
    rw [filter_true_of_mem (fun x hx => hmax (s.1,x) (mem_product.mpr ⟨(mem_product.mp hs).1,hx⟩))]
    exact hc
  obtain ⟨s,hs,hmin⟩ := exists_min_image _ (X.radius p) hn
  obtain ⟨Z,hz,hz'⟩ := X.scale_to p (mem_filter.mp hs).2.1
  refine ⟨Z,?_,?_⟩
  · simpa only [interior,hz] using (mem_filter.mp hs).2.2
  intro i
  by_contra! hh
  let D := (Z.interior p U).filter fun x => Z.residue p x = i
  have hd : D ⊆ Z.interior p U := filter_subset _ _
  have hd' : D ⊆ U := hd.trans (filter_subset _ _)
  obtain ⟨t,ht,hp,hmax⟩ := X.large_pair p (hd'.trans hu) hr hh
  obtain ⟨h₁,h₂⟩ := mem_product.mp ht
  have he : good t :=
    ⟨hp,le_trans hh (Nat.cast_le.mpr (card_le_card (show D ⊆ _ from
      fun x hx => mem_filter.mpr ⟨hd' hx,hmax _ (mem_product.mpr ⟨h₁,hx⟩)⟩)))⟩
  apply (hmin t (mem_filter.mpr ⟨product_subset_product hd' hd' ht,he⟩)).not_gt
  apply (hz' t).mp
  exact (red_iff (mem_filter.mp (hd h₂)).2 (mem_filter.mp (hd h₁)).2).mp
    ((mem_filter.mp h₂).2.trans (mem_filter.mp h₁).2.symm)

end Axis

end Erdos89.FinitePlace

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem disjoint_parts (I : Finset α) (G : α → Finset ι) :
    ∃ D : α → Finset ι, (I : Set α).PairwiseDisjoint D ∧
      (∀ i ∈ I, D i ⊆ G i) ∧ (I.biUnion D) = I.biUnion G ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (D i) (G j) ∨ Disjoint (D j) (G i) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨G,by simp,fun _ _ => Subset.rfl,rfl,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨D,ho,hs,he,hp⟩ := ih
    let D' := Function.update D i (G i \ I.biUnion G)
    have h₁ : D' i = G i \ I.biUnion G := Function.update_self ..
    have h₂ {j} (hj : j ∈ I) : D' j = D j :=
      Function.update_of_ne (show j ≠ i from by rintro rfl; exact hi hj) ..
    have h₃ (j) (hj : j ∈ I) : Disjoint (D' i) (G j) := by
      rw [h₁]
      exact disjoint_left.mpr fun _ hx hy =>
        (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨j,hj,hy⟩)
    refine ⟨D',?_,?_,?_,?_⟩
    · rw [coe_insert]
      have hd : (I : Set α).PairwiseDisjoint D' := by
        intro j hj k hk h
        change Disjoint (D' j) (D' k)
        rw [h₂ hj,h₂ hk]
        exact ho hj hk h
      apply hd.insert
      intro j hj _
      rw [h₂ hj]
      exact (h₃ _ hj).mono_right (hs _ hj)
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [h₁]; exact sdiff_subset
      · rw [h₂ hj]; exact hs _ hj
    · have hh : I.biUnion D' = I.biUnion D := biUnion_congr rfl (fun j hj => h₂ hj)
      rw [biUnion_insert,biUnion_insert,hh,he,h₁,sdiff_union_self_eq_union]
    · intro j hj k hk hne
      rcases mem_insert.mp hj with rfl | hj'
      · exact Or.inl (h₃ _ ((mem_insert.mp hk).resolve_left hne.symm))
      rcases mem_insert.mp hk with rfl | hk
      · exact Or.inr (h₃ _ hj')
      rw [h₂ hj',h₂ hk]
      exact hp _ hj' _ hk hne

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem quarter_cut (G : α → Finset ι) (I : Finset α)
    (hc : ∀ i ∈ I, 4*(G i).card ≤ (I.biUnion G).card) :
    ∃ J ⊆ I, (I.biUnion G).card ≤ 4*(J.biUnion G).card ∧
      2*(J.biUnion G).card ≤ (I.biUnion G).card := by
  let p := fun J : Finset α => (I.biUnion G).card ≤ 4*(J.biUnion G).card
  have hh : (I.powerset.filter p).Nonempty :=
    ⟨I,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,by unfold p; omega⟩⟩
  obtain ⟨J,hj,hmin⟩ := exists_min_image _ Finset.card hh
  obtain ⟨hs,hp⟩ := mem_filter.mp hj
  have he := mem_powerset.mp hs
  refine ⟨J,he,hp,?_⟩
  rcases J.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  have hn : ¬p (J.erase i) := fun h => (card_erase_lt_of_mem hi).not_ge
    (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans he),h⟩))
  have ht : (J.biUnion G).card ≤ (G i).card + ((J.erase i).biUnion G).card := by
    simpa only [← biUnion_insert,insert_erase hi] using card_union_le (G i) ((J.erase i).biUnion G)
  unfold p at hn
  have := hc _ (he hi)
  omega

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

variable {R Y J N K Q : ℝ} {I : Finset α} {F : α → Finset Segment} {S : Finset ℂ}
    {X X' : α → Finset ℂ} {k m : ℕ} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem distinct_labels {D E : Finset ι} (f : ι → α)
    (h : ∀ i, 4*(E.filter (fun x => f x = i)).card ≤ E.card) :
    ∃ S ⊆ D, ∃ T ⊆ E, D.card ≤ 2*S.card ∧ E.card ≤ 4*T.card ∧
      ∀ x ∈ S, ∀ y ∈ T, f x ≠ f y := by
  let G := fun i => E.filter fun x => f x = i
  have he : (E.image f).biUnion G = E := by
    ext x
    exact ⟨fun h => by obtain ⟨_,_,hx⟩ := mem_biUnion.mp h;exact (mem_filter.mp hx).1,
      fun hx => mem_biUnion.mpr ⟨f x,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩⟩
  obtain ⟨J,hj,h₁,h₂⟩ := quarter_cut G (E.image f) (by
    rw [he];exact fun i _ => h i)
  rw [he] at h₁ h₂
  have h₃ : J.biUnion G ⊆ E := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have ht : ∀ x ∈ J.biUnion G, f x ∈ J := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hx).2.symm ▸ hi
  have hu : ∀ y ∈ E \ J.biUnion G, f y ∉ J := by
    intro y hy hi
    obtain ⟨hy,hh⟩ := mem_sdiff.mp hy
    exact hh (mem_biUnion.mpr ⟨_,hi,mem_filter.mpr ⟨hy,rfl⟩⟩)
  let S := D.filter fun x => f x ∈ J
  have hs : S ⊆ D := filter_subset _ _
  have hd := card_sdiff_add_card_eq_card hs
  have hv := card_sdiff_add_card_eq_card h₃
  by_cases hl : D.card ≤ 2*S.card
  · exact ⟨S,hs,_,sdiff_subset,hl,by omega,fun _ hx _ hy he =>
      hu _ hy (he ▸ (mem_filter.mp hx).2)⟩
  exact ⟨D \ S,sdiff_subset,_,h₃,by omega,h₁,fun _ hx _ hy he =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he.symm ▸ ht _ hy⟩)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem large_one {D : Finset ι} (p : ι → Prop) [DecidablePred p] :
    ∃ S ⊆ D, D.card ≤ 2*S.card ∧ ((∀ x ∈ S, p x) ∨ ∀ x ∈ S, ¬ p x) := by
  have h := card_filter_add_card_filter_not (s := D) p
  by_cases hc : D.card ≤ 2*(D.filter p).card
  · exact ⟨_,filter_subset _ _,hc,Or.inl fun _ hx => (mem_filter.mp hx).2⟩
  exact ⟨D.filter (fun x => ¬p x),filter_subset _ _,by omega,
    Or.inr fun _ hx => (mem_filter.mp hx).2⟩

end Erdos89.Local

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

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Pair (P : Finset ℂ) (F : StableField) := (b : Bool) → Axis P F b

namespace Pair

variable (X : Pair P F)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def product (p : Place F.K) (s : Segment) :=
  val p ((X false).delta s) * val p ((X true).delta s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem both (p : Place F.K) (b : Bool) (s : Segment) :
    product X p s = val p ((X b).delta s) * val p ((X (!b)).delta s) := by
  cases b
  · rfl
  · exact mul_comm _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem product_eq (p : Place F.K) (hz : z ∈ all P) :
    product X p z.1 = product X p z.2 := by
  have hp : (X false).coeff (X false) (ofPair z) * (X true).coeff (X true) (ofPair z) = 1 := by
    apply Subtype.ext
    have hh := (X false).prod_slope (o := false) (X false) (X true) (X true)
      (unit_move _ hz) (freq_two _ hz)
    have hr (b) := div_self (X b).nz
    exact hh.trans (by rw [hr,hr,one_mul];rfl)
  have hs (b) : (X b).delta z.2 = (X b).coeff (X b) (ofPair z) * (X b).delta z.1 :=
    (X b).moved (o := false) (X b) hz
  unfold product
  rw [← map_mul,← map_mul,hs,hs,mul_mul_mul_comm,hp,one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def common (p : Place F.K) (S : Finset ℂ) :=
  S.filter fun x => ∀ b, val p ((X b).atPt x) ≤ 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bad (p : Place F.K) (S : Finset ℂ) := S \ common X p S

variable {X}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem common_iff : x ∈ common X p U ↔ x ∈ U ∧ ∀ b, val p ((X b).atPt x) ≤ 1 :=
  mem_filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bad_iff : x ∈ bad X p U ↔ x ∈ U ∧ ∃ b, 1 < val p ((X b).atPt x) := by
  simp only [bad,mem_sdiff,common_iff,not_and,not_forall,not_le]
  exact ⟨fun h => ⟨h.1,h.2 h.1⟩,fun h => ⟨h.1,fun _ => h.2⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem within (h : U ⊆ common X p P) (b : Bool) : (X b).inside p U :=
  fun _ hx => (common_iff.mp (h hx)).2 b

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bound (h : U ⊆ common X p P) (b : Bool) {s : Segment}
    (hs : s ∈ U ×ˢ U) : val p ((X b).delta s) ≤ 1 :=
  (Valuation.map_sub _ _ _).trans (max_le
    (within h b _ (mem_product.mp hs).2) (within h b _ (mem_product.mp hs).1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem product_le {s : Segment} (hs : s ∈ common X p P ×ˢ common X p P) :
    product X p s ≤ 1 :=
  mul_le_one₀ (bound Subset.rfl _ hs) zero_le (bound Subset.rfl _ hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem is_unit (b : Bool) (hz : z ∈ all P) (hu : z.2 ∈ common X p P ×ˢ common X p P)
    (hs : product X p z.1 = 1) : val p ((X b).delta z.2) = 1 := by
  have h := bound Subset.rfl b hu
  have ht := bound Subset.rfl (!b) hu
  rw [product_eq X p hz,both X p b] at hs
  exact le_antisymm h (hs.ge.trans (mul_le_of_le_one_right zero_le ht))

structure Balanced (X : Pair P F) (p : Place F.K) : Prop where
  near : 16 * (bad X p P).card ≤ P.card
  small : ∀ b i, 16 * (((X b).interior p P).filter (fun x => (X b).residue p x = i)).card ≤ P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Balanced.shrink (h : Balanced X p) (hu : U ⊆ common X p P) (b : Bool) (i) :
    16 * (U.filter (fun x => (X b).residue p x = i)).card ≤ P.card := by
  apply le_trans _ (h.small b i)
  gcongr
  exact fun _ hx => mem_filter.mpr ⟨(common_iff.mp (hu hx)).1,within hu b _ hx⟩

end Pair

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

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

namespace Pair

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem balance (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (hn : 16 < (P.card:ℝ))
    (h : Realization P F) (hp : M^50 ≤ (prime p:ℝ)) :
    ∃ X : Pair P F, Balanced X p := by
  have hr : 1 < (P.card:ℝ)/16 := by linarith
  have hc : (P.card:ℝ)/16 ≤ P.card := by linarith
  choose X hm hs using fun b =>
    (Axis.original h b).ball p (Subset.refl P) hr hc
  refine ⟨X,?_,?_⟩
  · let D := fun b => P \ (X b).interior p P
    have ht (b : Bool) : 32 * (D b).card ≤ P.card := by
      have hy := isolated_area (V := (X b).interior p P) a r (X b) hp sdiff_subset (filter_subset _ P)
        (U := D b) (fun _ hx => Axis.outside hx) ((X b).inside_interior p P)
      have hv : (32:ℝ) * (D b).card ≤ P.card := by
        have hu := a.rp
        apply le_of_mul_le_mul_right _ a.np
        have h' := mul_le_mul_of_nonneg_left (hm b)
          (show 0 ≤ R*(D b).card by positivity)
        have h'' := mul_le_mul_of_nonneg_right hR
          (show 0 ≤ (D b).card*(P.card:ℝ) by positivity)
        linarith only [hy,h',h'',sq_nonneg (P.card:ℝ)]
      exact_mod_cast hv
    have he : bad X p P ⊆ D false ∪ D true := by
      intro x hx
      obtain ⟨h₁,b,h₂⟩ := bad_iff.mp hx
      have h₃ : x ∈ D b := mem_sdiff.mpr ⟨h₁,fun h => h₂.not_ge (mem_filter.mp h).2⟩
      cases b
      · exact mem_union_left _ h₃
      · exact mem_union_right _ h₃
    have := (card_le_card he).trans (card_union_le ..)
    have := ht true
    have := ht false
    omega
  · intro b i
    have hh := hs b i
    unfold Erdos89.freq at hh
    have : (16:ℝ)*(((X b).interior p P).filter (fun x => (X b).residue p x = i)).card ≤
        P.card := by linarith only [hh]
    exact_mod_cast this

variable {X : Pair P F}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Balanced.partner (h : Balanced X p) (hv : V ⊆ common X p P)
    (hl : P.card ≤ 4*V.card) (b : Bool) (U : Finset ℂ) :
    ∃ S ⊆ U, ∃ T ⊆ V, U.card ≤ 2*S.card ∧ V.card ≤ 4*T.card ∧
      ∀ x ∈ S, ∀ y ∈ T, 1 ≤ val p ((X b).atPt y - (X b).atPt x) := by
  have ht (i) : 4*(V.filter fun x => (X b).residue p x = i).card ≤ V.card := by
    have := h.shrink hv b i
    omega
  obtain ⟨S,hs,T,ht,ha,hc,he⟩ := distinct_labels (D := U) _ ht
  refine ⟨S,hs,T,ht,ha,hc,?_⟩
  intro x hx y hy
  have hh := within hv b y (ht hy)
  rcases le_or_gt (val p ((X b).atPt x)) 1 with hi|hi
  · exact le_of_not_gt fun h => he _ hx _ hy (((red_iff hh hi).mpr h).symm)
  · rw [(val p).map_sub_eq_of_lt_right (hh.trans_lt hi)]
    exact hi.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Balanced.out_partner (h : Balanced X p) (hu : U ⊆ bad X p P)
    (hv : V ⊆ common X p P) (hl : P.card ≤ 2*V.card) :
    ∃ S ⊆ U, ∃ T ⊆ V, U.card ≤ 4*S.card ∧ P.card ≤ 8*T.card ∧
      (∀ s ∈ S ×ˢ T, 1 < product X p s) ∧
      ∃ b, (∀ x ∈ S, 1 < val p ((X b).atPt x)) ∧ (X b).inside p T := by
  have hh : ∃ b, ∃ D ⊆ U, U.card ≤ 2*D.card ∧ ∀ x ∈ D, 1 < val p ((X b).atPt x) := by
    obtain ⟨D,hd,hl,hf⟩ := large_one (D := U) fun x => 1 < val p ((X false).atPt x)
    rcases hf with hf|hf
    · exact ⟨false,D,hd,hl,hf⟩
    refine ⟨true,D,hd,hl,?_⟩
    intro x hx
    obtain ⟨b,hb⟩ := (bad_iff.mp (hu (hd hx))).2
    cases b
    · exact (hf x hx hb).elim
    · exact hb
  obtain ⟨b,D,hd,hd',hd''⟩ := hh
  obtain ⟨S,hs,T,ht,ha,hc,he⟩ := h.partner hv (by omega) (!b) D
  refine ⟨S,hs.trans hd,T,ht,by omega,by omega,?_,b,fun _ hx => hd'' _ (hs hx),
    within (ht.trans hv) b⟩
  intro s hst
  obtain ⟨hx,hy⟩ := mem_product.mp hst
  rw [both X p b,(X b).outer (hd'' _ (hs hx)) (within hv b _ (ht hy))]
  exact one_lt_mul_of_lt_of_le (hd'' _ (hs hx)) (he _ hx _ hy)

end Pair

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

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem area_charge (a : Stage P C H R Y J N K Q Z)
    {D U V : α → Finset ℂ} (hc : ∀ i ∈ I, (D i).card ≤ 4*(U i).card)
    (hd : ∀ i ∈ I, P.card ≤ 8*(V i).card)
    (he : R * ∑ i ∈ I, (((U i).card:ℝ)*(V i).card) < 3*(P.card:ℝ)^2) :
    R * ((I.biUnion D).card:ℝ) < 96 * P.card := by
  have hr := a.rp
  have hn := a.np
  apply lt_of_mul_lt_mul_right _ hn.le
  rw [mul_assoc]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr card_biUnion_le) hn.le) hr.le)
  rw [Nat.cast_sum,sum_mul]
  have hh : ∑ i ∈ I, ((D i).card:ℝ)*P.card ≤
      32 * ∑ i ∈ I, (((U i).card:ℝ)*(V i).card) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h₁ : ((D i).card:ℝ) ≤ 4*(U i).card := by exact_mod_cast hc _ hi
    have h₂ : (P.card:ℝ) ≤ 8*(V i).card := by exact_mod_cast hd _ hi
    exact (mul_le_mul h₁ h₂ hn.le (by positivity)).trans_eq (by ring)
  linarith only [mul_le_mul_of_nonneg_left hh hr.le,he]

namespace Pair

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inside_avoid {S : Finset ℂ} {X : Pair P F} (hs : S ⊆ P)
    (h : Disjoint S (bad X p P)) : S ⊆ common X p P := by
  intro x hx
  exact of_not_not fun he => disjoint_left.mp h hx (mem_sdiff.mpr ⟨hs hx,he⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def removed (P : Finset ℂ) (I : Finset α) (ps : α → Place F.K) (axes : α → Pair P F) :=
  I.biUnion fun i => bad (axes i) (ps i) P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem integral_loss (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i))
    (hc : P.card ≤ 2*(P \ removed P I ps axes).card) :
    R * ((removed P I ps axes).card:ℝ) < 96 * P.card := by
  let G := fun i => bad (axes i) (ps i) P
  let V := P \ removed P I ps axes
  have ht (i) (hi : i ∈ I) : V ⊆ common (axes i) (ps i) P :=
    inside_avoid sdiff_subset (disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hi,hy⟩)))
  obtain ⟨D,ho,hs,he,hd⟩ := disjoint_parts I G
  choose! U h₁ T h₂ h₃ h₄ ha hb using fun i hi =>
    (hh i hi).out_partner (hs i hi) (ht i hi) hc
  have hu (i) (hi : i ∈ I) : U i ⊆ P := ((h₁ i hi).trans (hs i hi)).trans sdiff_subset
  have hv (i) (hi : i ∈ I) : T i ⊆ P := (h₂ i hi).trans sdiff_subset
  have hl (i) (hi : i ∈ I) (j) (hj : j ∈ I) (hx : Disjoint (D j) (G i))
      {s : Segment} (hs : s ∈ U j ×ˢ T j) : product (axes i) (ps i) s ≤ 1 :=
    product_le (product_subset_product
      (inside_avoid (hu j hj) (hx.mono_left (h₁ j hj))) ((h₂ j hj).trans (ht i hi)) hs)
  have hf : Exterior P F I U T M := by
    refine ⟨⟨hu,hv,ho.mono_on (fun i hi => h₁ i hi),?_⟩,?_⟩
    · intro i hi j hj z hz hx hy
      by_contra hne
      rcases hd i hi j hj hne with ht|ht
      · have he' := hl j hj i hi ht hx
        rw [product_eq _ _ hz] at he'
        exact (ha _ hj _ hy).not_ge he'
      · have he' := hl i hi j hj ht hy
        rw [← product_eq _ _ hz] at he'
        exact (ha _ hi _ hx).not_ge he'
    · intro i hi
      obtain ⟨b,hb⟩ := hb _ hi
      exact ⟨ps i,b,axes i b,hp i hi,hb⟩
  have hy := area_charge a h₃ h₄ (hf.area a r hi)
  rw [he] at hy
  exact hy

end Pair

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

variable {Y R J N : ℝ} {U' V' : α → Finset ℂ} {q : ℤ}

variable {ps : α → Place F.K} {axes : α → Pair P F} {D' : α → Finset ℂ}

namespace Pair

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem integral_all (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i)) :
    R * ((removed P I ps axes).card:ℝ) < 96 * P.card := by
  induction I using Finset.induction_on with
  | empty => simpa [removed] using a.np
  | @insert i I h ih =>
    have hc := ih ((Nat.cast_le.mpr (card_le_card (subset_insert i I))).trans hi)
      (fun _ hj => hp _ (mem_insert_of_mem hj)) (fun _ hj => hh _ (mem_insert_of_mem hj))
    have hl : 16*(removed P I ps axes).card ≤ P.card := by
      have : (16:ℝ)*(removed P I ps axes).card ≤ P.card := by
        linarith only [hc,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg
          (removed P I ps axes).card)]
      exact_mod_cast this
    apply integral_loss a r hi hp hh
    have ht := (hh i (mem_insert_self ..)).near
    have he : (removed P (insert i I) ps axes).card ≤
        (bad (axes i) (ps i) P).card + (removed P I ps axes).card := by
      unfold removed;rw [biUnion_insert];exact card_union_le ..
    have := card_le_card_sdiff_add_card (s := P) (t := removed P (insert i I) ps axes)
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem integral (a : Stage P C H R Y J N K Q Z) (r : Reserves K Z B M k m)
    (hR : 4096 ≤ R) (hi : (I.card:ℝ) ≤ N) (hp : ∀ i ∈ I, M^50 ≤ (prime (ps i):ℝ))
    (hh : ∀ i ∈ I, Balanced (axes i) (ps i)) :
    ∃ S ⊆ P, R*((P \ S).card:ℝ) < 96 * P.card ∧ P.card ≤ 2*S.card ∧
      ∀ i ∈ I, S ⊆ common (axes i) (ps i) P := by
  have hc := integral_all a r hR hi hp hh
  refine ⟨P \ removed P I ps axes,sdiff_subset,?_,?_,?_⟩
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (card_le_card (show P \ (P \ removed P I ps axes) ⊆ removed P I ps axes by
        intro x hx
        exact of_not_not (fun h => (mem_sdiff.mp hx).2
          (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,h⟩))))) a.rp.le) hc
  · have hn : 2*(removed P I ps axes).card ≤ P.card := by
      have : (2:ℝ)*(removed P I ps axes).card ≤ P.card := by
        linarith only [hc,a.np,mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg
          (removed P I ps axes).card)]
      exact_mod_cast this
    have := card_le_card_sdiff_add_card (s := P) (t := removed P I ps axes)
    omega
  · intro i hm
    exact inside_avoid sdiff_subset (disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,hm,hy⟩)))

end Pair

end Erdos89.FinitePlace

end
end
