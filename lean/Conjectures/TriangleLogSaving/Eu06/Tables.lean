import Conjectures.TriangleLogSaving.Eu06.BoundSpec
import Conjectures.TriangleLogSaving.Eu06.SignSpec
open Finset Real
open scoped Classical
noncomputable section

namespace EU6.Final
def sig (n x : ℕ) := (Icc 1 n).filter fun i => i^16 ≤ n ∧ i ∣ x

def ordinary (n : ℕ) (U V : Finset Edge) :=
  ∀ t : ℕ × ℝ,
    (U.filter fun e => (e.2.1,wt n e.1.1) = t).card =
    (V.filter fun e => (e.2.1,wt n e.1.1) = t).card ∧
    (U.filter fun e => (e.2.2,wt n e.1.2) = t).card =
    (V.filter fun e => (e.2.2,wt n e.1.2) = t).card

def full (n : ℕ) (U V : Finset Edge) :=
  ∀ t : ℕ × Finset ℕ,
    (U.filter fun e => (e.2.1,sig n e.1.1) = t).card =
    (V.filter fun e => (e.2.1,sig n e.1.1) = t).card ∧
    (U.filter fun e => (e.2.2,sig n e.1.2) = t).card =
    (V.filter fun e => (e.2.2,sig n e.1.2) = t).card

def Tables (n : ℕ) (U V : Finset Edge) : Prop :=
  ((U ⊆ edges n ∧ V ⊆ edges n ∧ Disjoint U V ∧ ordinary n U V ∧
    ∀ e ∈ U ∪ V, |wt n e.1.1| = 1 ∧ |wt n e.1.2| = 1) ∧
    (∀ e ∈ U, wt n e.1.1 * wt n e.1.2 = 1) ∧
    (∀ e ∈ V, wt n e.1.1 * wt n e.1.2 = -1)) ∧
  (∀ e ∈ U ∪ V, Odd e.1.1 ∧ Odd e.1.2) ∧ full n U V

def Achieve : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max 4 N, Even n ∧
    ∃ U V, Tables n U V ∧ δ*n/(1+log n)^2 ≤ (U.card:ℝ)

variable {α β : Type} {H U V : Finset α} {t : α → ℕ} {F : α → Edge}

def Same (U V : Finset α) (t : α → ℕ) : Prop :=
  ∀ z, (U.filter fun x => t x = z).card = (V.filter fun x => t x = z).card

lemma Same.integral (h : Same U V t) (w : ℕ → ℕ) :
    (∑ x ∈ U, w (t x)) = ∑ x ∈ V, w (t x) := by
  let B := (U.image t) ∪ (V.image t)
  have h' (A : Finset α) (ha : A.image t ⊆ B) :
      ∑ x ∈ A, w (t x) = ∑ z ∈ B, (A.filter fun x => t x = z).card * w z := by
    rw [← sum_fiberwise_of_maps_to (show ∀ x ∈ A, t x ∈ B from
      fun x hx => ha (mem_image_of_mem _ hx))]
    apply sum_congr rfl
    intro z _
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2
  rw [h' U subset_union_left,h' V subset_union_right]
  exact sum_congr rfl fun z _ => by rw [h z]

lemma Same.card (h : Same U V t) : U.card = V.card := by
  simpa using h.integral (fun _ => 1)

lemma Same.transfer [DecidableEq β] (h : Same U V t) (hu : U ⊆ H) (hv : V ⊆ H)
    (hi : Set.InjOn F ↑H) (g : Edge → β) (g' : ℕ → β)
    (hg : ∀ x ∈ H, g (F x) = g' (t x)) (z : β) :
    ((U.image F).filter fun e => g e = z).card = ((V.image F).filter fun e => g e = z).card := by
  have h' (A : Finset α) (ha : A ⊆ H) :
      ((A.image F).filter fun e => g e = z).card = ∑ x ∈ A, if g' (t x) = z then 1 else 0 := by
    rw [filter_image,card_image_of_injOn (hi.mono ((filter_subset _ _).trans ha)),card_filter]
    exact sum_congr rfl fun x hx => by rw [hg x (ha hx)]
  rw [h' U hu,h' V hv]
  exact h.integral (fun x => if g' x = z then 1 else 0)

def sign (b : Bool) : ℝ := if b then 1 else -1

lemma push {n : ℕ} (l r : α → ℕ) (L R : ℕ → Bool)
    (pl pr : ℕ → ℕ) (sl sr : ℕ → Finset ℕ)
    (hi : Set.InjOn F ↑H)
    (ho : ∀ x ∈ H, F x ∈ edges n ∧ Odd (F x).1.1 ∧ Odd (F x).1.2)
    (hl : ∀ x ∈ H, (F x).2.1 = pl (l x) ∧ wt n (F x).1.1 = sign (L (l x)) ∧
      sig n (F x).1.1 = sl (l x))
    (hr : ∀ x ∈ H, (F x).2.2 = pr (r x) ∧ wt n (F x).1.2 = sign (R (r x)) ∧
      sig n (F x).1.2 = sr (r x))
    (hb : let A := H.filter fun x => L (l x) = R (r x)
          let B := H.filter fun x => L (l x) ≠ R (r x)
          ∀ v, (A.filter fun x => l x = v).card = (B.filter fun x => l x = v).card ∧
          (A.filter fun x => r x = v).card = (B.filter fun x => r x = v).card) :
    ∃ U V, Tables n U V ∧ 2*U.card = H.card := by
  let A := H.filter fun x => L (l x) = R (r x)
  let B := H.filter fun x => L (l x) ≠ R (r x)
  have ha : A ⊆ H := filter_subset _ _
  have hb' : B ⊆ H := filter_subset _ _
  have h₁ : Same A B l := fun v => (hb v).1
  have h₂ : Same A B r := fun v => (hb v).2
  have hs : H.image F ⊆ edges n := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact (ho x hx).1
  have hw : A.image F ∪ B.image F ⊆ H.image F := union_subset (image_mono F ha) (image_mono F hb')
  have hp : ∀ e ∈ A.image F, wt n e.1.1 * wt n e.1.2 = 1 := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    rw [(hl x (ha hx)).2.1,(hr x (ha hx)).2.1,(mem_filter.mp hx).2]
    unfold sign
    split <;> norm_num
  have hm : ∀ e ∈ B.image F, wt n e.1.1 * wt n e.1.2 = -1 := by
    intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    rw [(hl x (hb' hx)).2.1,(hr x (hb' hx)).2.1]
    have ht : L (l x) ≠ R (r x) := (mem_filter.mp hx).2
    generalize L (l x) = u at *
    generalize R (r x) = v at *
    cases u <;> cases v <;> norm_num [sign] at *
  refine ⟨A.image F,B.image F,⟨⟨⟨(image_mono F ha).trans hs,(image_mono F hb').trans hs,?_,?_,?_⟩,
    hp,hm⟩,?_,?_⟩,?_⟩
  · exact disjoint_left.mpr fun e he hf => by linarith only [hp e he,hm e hf]
  · intro z
    exact ⟨h₁.transfer ha hb' hi (fun e => (e.2.1,wt n e.1.1)) (fun t => (pl t,sign (L t)))
      (fun x hx => Prod.ext (hl x hx).1 (hl x hx).2.1) z,
      h₂.transfer ha hb' hi (fun e => (e.2.2,wt n e.1.2)) (fun t => (pr t,sign (R t)))
      (fun x hx => Prod.ext (hr x hx).1 (hr x hx).2.1) z⟩
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hw he)
    rw [(hl x hx).2.1,(hr x hx).2.1]
    unfold sign
    split_ifs <;> norm_num
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hw he)
    exact (ho x hx).2
  · intro z
    exact ⟨h₁.transfer ha hb' hi (fun e => (e.2.1,sig n e.1.1)) (fun t => (pl t,sl t))
      (fun x hx => Prod.ext (hl x hx).1 (hl x hx).2.2) z,
      h₂.transfer ha hb' hi (fun e => (e.2.2,sig n e.1.2)) (fun t => (pr t,sr t))
      (fun x hx => Prod.ext (hr x hx).1 (hr x hx).2.2) z⟩
  rw [card_image_of_injOn (hi.mono ha),two_mul]
  nth_rw 2 [h₁.card]
  exact card_filter_add_card_filter_not (fun x => L (l x) = R (r x))
end EU6.Final
