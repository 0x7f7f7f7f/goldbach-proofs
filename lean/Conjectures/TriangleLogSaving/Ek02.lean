import Mathlib

namespace EkJ
open Finset
open scoped Classical
variable {α V : Type}

/-- Directed trails. Vertices may repeat but edges cannot. -/
inductive Trail (a b : α → V) : Finset α → V → V → Prop
  | nil (v : V) : Trail a b ∅ v v
  | step {S : Finset α} {u : V} (e : α) (h : Trail a b S u (a e)) (hn : e ∉ S) :
      Trail a b (insert e S) u (b e)

theorem telescopes {a b : α → V} {S : Finset α} {u v : V}
    (h : Trail a b S u v) (f : V → ℝ) :
    (∑ e ∈ S, (f (b e) - f (a e))) = f v - f u := by
  induction h with
  | nil => simp
  | step e h hn ih => rw [sum_insert hn,ih]; ring

theorem initial {a b : α → V} {S : Finset α} {u v : V}
    (h : Trail a b S u v) (e : α) (he : e ∈ S) :
    ∃ Q ⊆ S, e ∈ Q ∧ Trail a b Q u (b e) := by
  induction h with
  | nil => simp at he
  | @step D x i h hn ih =>
    rcases mem_insert.mp he with eq|hm
    · subst i
      exact ⟨_,Subset.refl _,mem_insert_self ..,Trail.step _ h hn⟩
    obtain ⟨Q,hQ,hmem,htr⟩ := ih hm
    exact ⟨Q,Subset.trans hQ (subset_insert ..),hmem,htr⟩

/-- The maximum over a finite family of trail weights is a feasible
potential. Reusing an edge can only close a nonpositive circuit. -/
theorem potential (E : Finset α) (a b : α → V) (w : α → ℝ)
    (hc : ∀ D ⊆ E, (∀ f : V → ℝ, (∑ e ∈ D, (f (b e) - f (a e))) = 0) → (∑ e ∈ D, w e) ≤ 0) :
    ∃ f : V → ℝ, ∀ e ∈ E, w e ≤ f (b e) - f (a e) := by
  let W := fun S : Finset α => ∑ e ∈ S, w e
  let paths := fun v => E.powerset.filter fun S => ∃ x, Trail a b S x v
  have exists_best (v) : ∃ S ∈ paths v, ∀ D ∈ paths v, W D ≤ W S := by
    apply exists_max_image
    exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),v,Trail.nil _⟩⟩
  choose P hp hm using exists_best
  refine ⟨fun v => W (P v),?_⟩
  intro e he
  obtain ⟨hs,x,h⟩ := mem_filter.mp (hp (a e))
  have sub := mem_powerset.mp hs
  apply le_sub_iff_add_le.mpr
  by_cases h' : e ∈ P (a e)
  · obtain ⟨Q,hQ,hmem,htr⟩ := initial h _ h'
    have hi : e ∉ P (a e) \ Q := fun he => (mem_sdiff.mp he).2 hmem
    have hbal (f : V → ℝ) :
        (∑ i ∈ insert e (P (a e) \ Q), (f (b i) - f (a i))) = 0 := by
      rw [sum_insert hi,sum_sdiff_eq_sub hQ,telescopes h f,telescopes htr f]
      ring
    have hbill := hc _ (insert_subset he (Subset.trans sdiff_subset sub)) hbal
    rw [sum_insert hi,sum_sdiff_eq_sub hQ] at hbill
    refine le_trans ?_ (hm _ Q (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans hQ sub),x,htr⟩))
    unfold W
    linarith only [hbill]
  · refine le_trans ?_ (hm _ (insert e (P (a e))) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset he sub),x,Trail.step e h h'⟩))
    unfold W
    rw [sum_insert h']


end EkJ

namespace EkJ
open Finset

theorem residual {α V : Type} (E : Finset α) (a b : α → V) (w : α → ℝ)
    (oracle : ∀ (p q : α → V) (g : α → ℝ),
      (∀ D ⊆ E, (∀ f : V → ℝ, (∑ e ∈ D, (f (q e) - f (p e))) = 0) → (∑ e ∈ D, g e) ≤ 0) →
      ∃ f : V → ℝ, ∀ e ∈ E, g e ≤ f (q e) - f (p e)) :
    ∃ D ⊆ E, (∀ f : V → ℝ, (∑ e ∈ D, (f (b e) - f (a e))) = 0) ∧
      ∃ f : V → ℝ, (∑ e ∈ E, max (w e - (f (b e) - f (a e))) 0) = ∑ e ∈ D, w e := by
  classical
  let good (D : Finset α) := ∀ f : V → ℝ, (∑ e ∈ D, (f (b e) - f (a e))) = 0
  have hne : (E.powerset.filter good).Nonempty := by
    exact ⟨∅, by simp [good]⟩
  obtain ⟨D, hD, hmax⟩ := exists_max_image (E.powerset.filter good)
    (fun D => ∑ e ∈ D, w e) hne
  obtain ⟨hsub, hgood⟩ := mem_filter.mp hD
  have hDE := mem_powerset.mp hsub
  have extendSum (C : Finset α) (hC : C ⊆ E) (z : α → ℝ) :
      (∑ e ∈ C, z e) = ∑ e ∈ E, if e ∈ C then z e else 0 := by
    have h : E.filter (· ∈ C) = C := by
      ext e
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun he => hC he)
    rw [← sum_filter, h]
  let p := fun e => if e ∈ D then b e else a e
  let q := fun e => if e ∈ D then a e else b e
  let g := fun e => if e ∈ D then -w e else w e
  have hor : ∀ C ⊆ E, (∀ f : V → ℝ, (∑ e ∈ C, (f (q e) - f (p e))) = 0) →
      (∑ e ∈ C, g e) ≤ 0 := by
    intro C hC hc
    let T := E.filter (fun e => if e ∈ D then e ∉ C else e ∈ C)
    have htoggle (z : α → ℝ) :
        (∑ e ∈ T, z e) = (∑ e ∈ D, z e) + ∑ e ∈ C, if e ∈ D then -z e else z e := by
      unfold T
      rw [sum_filter, extendSum D hDE z, extendSum C hC, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro e _
      by_cases hd : e ∈ D <;> by_cases ht : e ∈ C <;> simp [hd, ht]
    have ht : good T := by
      intro f
      rw [htoggle, hgood f, zero_add]
      refine Eq.trans (sum_congr rfl ?_) (hc f)
      intro e _
      by_cases hd : e ∈ D <;> simp [hd, p, q]
    have hle := hmax T (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ht⟩)
    change (∑ e ∈ T, w e) ≤ ∑ e ∈ D, w e at hle
    rw [htoggle] at hle
    exact (le_of_add_le_add_left (hle.trans_eq (add_zero _).symm))
  obtain ⟨f, hf⟩ := oracle p q g hor
  refine ⟨D, hDE, hgood, f, ?_⟩
  have heq : (∑ e ∈ E, max (w e - (f (b e) - f (a e))) 0) =
      ∑ e ∈ D, (w e - (f (b e) - f (a e))) := by
    rw [extendSum D hDE]
    refine sum_congr rfl ?_
    intro e he
    have hp := hf e he
    by_cases hd : e ∈ D
    · simp only [p, q, g, ite_eq_left hd] at hp ⊢
      exact max_eq_left (by linarith)
    · simp only [p, q, g, ite_eq_right hd] at hp ⊢
      exact max_eq_right (sub_nonpos.mpr hp)
  rw [heq, sum_sub_distrib, hgood f, sub_zero]

end EkJ

namespace EkJ
open Finset
open scoped Classical

theorem balance {α V : Type} [DecidableEq V] (U W : Finset α) (c : α → V) :
    (∀ t, (U.filter (fun e => c e = t)).card = (W.filter (fun e => c e = t)).card) ↔
    (∀ f : V → ℝ, (∑ e ∈ U, f (c e)) = ∑ e ∈ W, f (c e)) := by
  constructor
  · intro h f
    let S := U.image c ∪ W.image c
    have hU : ∀ e ∈ U, c e ∈ S := fun e he => mem_union_left _ (mem_image_of_mem c he)
    have hW : ∀ e ∈ W, c e ∈ S := fun e he => mem_union_right _ (mem_image_of_mem c he)
    rw [←sum_fiberwise_of_maps_to hU, ←sum_fiberwise_of_maps_to hW]
    refine sum_congr rfl fun t _ => ?_
    have hs (A : Finset α) :
        (∑ e ∈ A.filter (fun e => c e = t), f (c e)) =
          ((A.filter (fun e => c e = t)).card:ℝ) * f t := by
      rw [sum_congr rfl (g:=fun _ => f t) (fun e he => congrArg f (mem_filter.mp he).2),
        sum_const, nsmul_eq_mul]
    rw [hs U, hs W, h t]
  · intro h t
    have hs := h (fun y => if y = t then 1 else 0)
    simp only [←sum_filter, sum_const, nsmul_eq_mul, mul_one] at hs
    exact_mod_cast hs

theorem weak {α V : Type} [DecidableEq V] (E U W : Finset α) (a b : α → V) (w : α → ℝ)
    (hu : U ⊆ E) (hv : W ⊆ E) (hd : Disjoint U W)
    (ha : ∀ t, (U.filter (fun e => a e = t)).card = (W.filter (fun e => a e = t)).card)
    (hb : ∀ t, (U.filter (fun e => b e = t)).card = (W.filter (fun e => b e = t)).card)
    (u v : V → ℝ) :
    (∑ e ∈ U, w e) - (∑ e ∈ W, w e) ≤ ∑ e ∈ E, |w e - u (a e) - v (b e)| := by
  let g (e : α) := w e - u (a e) - v (b e)
  calc
    _ = (∑ e ∈ U, g e) - (∑ e ∈ W, g e) := by
      simp only [g, sum_sub_distrib, (balance U W a).mp ha u, (balance U W b).mp hb v]
      ring
    _ ≤ (∑ e ∈ U, |g e|) + ∑ e ∈ W, |g e| := by
      rw [sub_eq_add_neg, ←sum_neg_distrib]
      exact add_le_add (sum_le_sum fun _ _ => le_abs_self _) (sum_le_sum fun _ _ => neg_le_abs _)
    _ = ∑ e ∈ U ∪ W, |g e| := (sum_union hd).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (union_subset hu hv) (fun _ _ _ => abs_nonneg _)

end EkJ

namespace EkJ
open Finset
open scoped Classical
variable {α V : Type}

def pair (E : Finset α) := E ×ˢ (univ : Finset Bool)
noncomputable def side (E : Finset α) (D : Finset (α × Bool)) (b : Bool) := E.filter fun x => (x,b) ∈ D

lemma parts {E : Finset α} {D : Finset (α × Bool)} (h : D ⊆ pair E)
    (f : α × Bool → ℝ) (w : α → ℝ)
    (hp : ∀ e, f (e,true) = w e) (hm : ∀ e, f (e,false) = -w e) :
    (∑ e ∈ D, f e) =
      (∑ e ∈ side E D true, w e) - ∑ e ∈ side E D false, w e := by
  have he : (pair E).filter (· ∈ D) = D := by
    ext x
    exact mem_filter.trans ⟨And.right,fun hx => ⟨h hx,hx⟩⟩
  calc
    _ = ∑ e ∈ (pair E).filter (· ∈ D), f e := by rw [he]
    _ = _ := by
      simp only [side,pair,sum_filter,sum_product,Fintype.sum_bool,hp,hm,sum_add_distrib]
      rw [sub_eq_add_neg,←sum_neg_distrib]
      congr 1
      exact sum_congr rfl fun e _ => by split <;> simp

lemma cancel (P N : Finset α) (w : α → ℝ) :
    (∑ e ∈ P \ N, w e) - (∑ e ∈ N \ P, w e) =
    (∑ e ∈ P, w e) - (∑ e ∈ N, w e) := by
  have h1 := sum_inter_add_sum_sdiff P N w
  have h2 := sum_inter_add_sum_sdiff N P w
  rw [inter_comm N P] at h2
  linarith

/-- Integral duality for any finite bipartite multigraph, including
parallel edges or negative weights. Use one unit-capacity edge in each
direction and cancel pairs that are used in both directions. -/
theorem strong [DecidableEq V] (E : Finset α) (a b : α → V) (w : α → ℝ) :
    ∃ U W : Finset α, U ⊆ E ∧ W ⊆ E ∧ Disjoint U W ∧
      (∀ t : V, (U.filter fun e => a e = t).card = (W.filter fun e => a e = t).card ∧
        (U.filter fun e => b e = t).card = (W.filter fun e => b e = t).card) ∧
      ∃ u v : V → ℝ, (∑ e ∈ E, |w e - u (a e) - v (b e)|) =
        (∑ e ∈ U, w e) - ∑ e ∈ W, w e := by
  let l : α × Bool → V ⊕ V := fun e => if e.2 then .inr (b e.1) else .inl (a e.1)
  let r : α × Bool → V ⊕ V := fun e => if e.2 then .inl (a e.1) else .inr (b e.1)
  let g : α × Bool → ℝ := fun e => if e.2 then w e.1 else -w e.1
  obtain ⟨D,hd,hbal,f,hf⟩ := residual (pair E) l r g (potential _)
  let P := side E D true
  let N := side E D false
  have sub (d) : side E D d ⊆ E := filter_subset ..
  refine ⟨P \ N,N \ P,Subset.trans sdiff_subset (sub true),Subset.trans sdiff_subset (sub false),
    disjoint_left.mpr (fun x h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1),?_,?_⟩
  · have h (v : V ⊕ V → ℝ) (u : α → ℝ) (h : ∀ e, v (.inl (a e)) - v (.inr (b e)) = u e) :
        (∑ e ∈ P \ N, u e) = ∑ e ∈ N \ P, u e := by
      rw [←sub_eq_zero,cancel]
      exact (parts hd (fun e => v (r e) - v (l e)) u (fun e => h e)
        (fun e => by simp [l,r,←h])).symm.trans (hbal v)
    have h1 := (balance (P \ N) (N \ P) a).mpr fun k =>
      h (Sum.elim k (fun _ => 0)) (fun e => k (a e)) (by simp)
    have h2 := (balance (P \ N) (N \ P) b).mpr fun k =>
      h (Sum.elim (fun _ => 0) (fun i => -k i)) (fun e => k (b e)) (by simp)
    exact fun t => ⟨h1 t,h2 t⟩
  · refine ⟨fun i => f (.inl i),fun j => -f (.inr j),?_⟩
    rw [cancel]
    refine Eq.trans ?_ (hf.trans (parts hd g w (fun e => rfl) (fun e => rfl)))
    unfold pair
    rw [sum_product]
    refine sum_congr rfl fun e _ => ?_
    simp only [Fintype.sum_bool,g,r,l,ite_true,Bool.false_eq_true,ite_false]
    rw [abs_eq_max_neg]
    generalize w e = x, f (Sum.inl (a e)) = y, f (Sum.inr (b e)) = z
    simp only [max_def]
    split_ifs <;> linarith


end EkJ

theorem Conjectures.TriangleLogSaving.Ek02 : (open scoped Classical in
∀ n : ℕ, 4 ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let w := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 * c e.1.2
let row := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, c e.1.1)
let col := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, c e.1.2)
let bal := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 ∀ t : ℕ × ℝ, ((U.filter fun e => row e = t).card = (V.filter fun e => row e = t).card) ∧
  ((U.filter fun e => col e = t).card = (V.filter fun e => col e = t).card)
∀ τ : ℝ,
 (∀ u v : ℕ × ℝ → ℝ, τ ≤ ∑ e ∈ E, |w e - u (row e) - v (col e)|) ↔
 (∃ U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)), U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧ bal U V ∧
 τ ≤ (∑ e ∈ U, w e) - ∑ e ∈ V, w e)) := by
  classical
  intro n _ _ L m J E c w row col bal τ
  constructor
  · intro h
    obtain ⟨U,V,hu,hv,hd,hb,u,v,he⟩ := EkJ.strong E row col w
    exact ⟨U,V,hu,hv,hd,hb,(h u v).trans_eq he⟩
  · rintro ⟨U,V,hu,hv,hd,hb,h⟩ u v
    exact h.trans (EkJ.weak E U V row col w hu hv hd
      (fun t => (hb t).1) (fun t => (hb t).2) u v)
