import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Expansion

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! Sizes, leading terms, and the range of variables of quotient components. -/
noncomputable section
namespace StanleyRed.Decoration
open Polynomial RTree
open scoped Classical

def Fit (ρ : RTree → RTree) (b : ℕ) (s : Bag) := ∀ A ∈ s, (ρ A).order = b

variable {ρ : RTree → RTree} {s t : Bag} {m : Multiset Bag} {b j : ℕ}

theorem Fit.ref (B : RTree) (s : Bag) : Fit (fun _ => B) B.order s := fun _ _ => rfl

theorem Fit.mono (h : Fit ρ b s) (hle : t ≤ s) : Fit ρ b t :=
  fun _ ha => h _ (Multiset.mem_of_le hle ha)

theorem Fit.left (h : Fit ρ b (s+t)) : Fit ρ b s :=
  fun _ ha => h _ (Multiset.mem_add.mpr (.inl ha))

theorem Fit.right (h : Fit ρ b (s+t)) : Fit ρ b t :=
  fun _ ha => h _ (Multiset.mem_add.mpr (.inr ha))

theorem Fit.inside (h : Fit ρ b m.sum) (hs : s ∈ m) : Fit ρ b s :=
  h.mono (Multiset.le_sum_of_mem hs)

theorem body_monic (ρ : RTree → RTree) (s : Bag) : (body ρ s).Monic := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [body_cons]; exact (ρ a).L_monic.mul ih

theorem Fit.degree (h : Fit ρ b s) : (body ρ s).natDegree = b * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [body_cons, (ρ a).L_monic.natDegree_mul (body_monic ..), (ρ a).L_degree,
      h a (by simp), ih (fun t ht => h t (by simp [ht])), Multiset.card_cons, Nat.mul_add,
      Nat.mul_one, Nat.add_comm]

theorem Fit.leading (h : Fit ρ b s) : (body ρ s).coeff (b*s.card) = 1 := by
  rw [← h.degree, (body_monic ..).coeff_natDegree]

theorem Fit.vanish (h : Fit ρ b s) (hj : b*s.card < j) : (body ρ s).coeff j = 0 :=
  coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hj)

theorem Fit.deriv (h : Fit ρ b s) (hj : b ≤ j) : dcoeff j (body ρ s) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hd : dcoeff j (ρ a).L = 0 := (ρ a).dcoeff_L_high fun x hx =>
      (child_lt hx).trans_le ((h a (by simp)).trans_le hj)
    rw [body_cons, dcoeff_mul, hd, ih (fun t ht => h t (by simp [ht]))]
    simp

theorem Fit.mark (h : Fit ρ b s) (hj : b ≤ j) :
    MvPolynomial.pderiv j (closeP (body ρ s)) = (body ρ s).coeff j := by
  rw [pderiv_closeP, h.deriv hj, map_zero, add_zero]

theorem Fit.unmarked (h : Fit ρ b s) (hj : b ≤ j) (i : ℕ) :
    MvPolynomial.pderiv j ((body ρ s).coeff i) = 0 := by
  rw [← coeff_dcoeff, h.deriv hj, coeff_zero]

theorem Fit.projection {b : ℕ} (hb : 0 < b) (h : Fit ρ b s) :
    project b (closeP (body ρ s)) = p s.card := by
  have e : (body ρ s).map (project b).toRingHom = X ^ (b * s.card) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [body_cons, Polynomial.map_mul, project_L _ _ (h a (by simp)).le, h a (by simp),
        ih (fun t ht => h t (by simp [ht])), Multiset.card_cons, Nat.mul_succ, pow_add, mul_comm]
  change (project b).toRingHom (closeP _) = _
  rw [closeP_power _ e]
  change project b (p (b * s.card)) = _
  rw [project_p, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hb]

def Nonvoid (m : Multiset Bag) := ∀ s ∈ m, 0 < s.card

theorem Nonvoid.bound (h : Nonvoid m) : m.card ≤ m.sum.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have h₁ := h a (by simp)
    have h₂ := ih (fun s hs => h s (by simp [hs]))
    rw [Multiset.card_cons, Multiset.sum_cons, Multiset.card_add]
    omega

namespace Pack
variable {P : Pack} {a : State}

theorem valid (ha : a ∈ P.cuts) :
    (close a).sum = P.labels ∧ Nonvoid (close a) := by
  induction P generalizing a with
  | atom A =>
    simp only [cuts, Multiset.mem_singleton] at ha
    simp [ha, close, labels, Nonvoid]
  | join P Q hp hq =>
    simp only [cuts,Multiset.mem_bind,Multiset.mem_cons,Multiset.mem_singleton] at ha
    obtain ⟨u,hu,v,hv,he⟩ := ha
    obtain ⟨e₁,h₁⟩ := hp hu
    obtain ⟨e₂,h₂⟩ := hq hv
    have hpos := h₁ u.1 (by simp [close])
    rcases he with rfl|rfl
    · constructor
      · rw [labels, ← e₁, ← e₂]
        simp only [close, keep, Multiset.sum_cons, Multiset.sum_add]
        ac_rfl
      intro s hs
      simp only [keep,close,Multiset.mem_cons,Multiset.mem_add] at hs
      rcases hs with rfl|hs|hs
      · rw [Multiset.card_add]; omega
      · exact h₁ s (by simp [close,hs])
      exact h₂ s (by simp [close,hs])
    constructor
    · rw [labels, ← e₁, ← e₂]
      simp only [close, drop, Multiset.sum_cons, Multiset.sum_add]
      ac_rfl
    intro s hs
    simp only [drop,close,Multiset.mem_cons,Multiset.mem_add] at hs
    rcases hs with rfl|hs|hs
    · exact hpos
    · exact h₁ s (by simp [close,hs])
    exact h₂ s (by simpa [close])

theorem valid_mark (ha : a ∈ P.marked) :
    a.1 + a.2.sum = P.labels ∧ 0 < a.1.card ∧ Nonvoid a.2 := by
  obtain ⟨u,hu,hm⟩ := Multiset.mem_bind.mp ha
  obtain ⟨s,hs,rfl⟩ := Multiset.mem_map.mp hm
  have hv := valid hu
  change s + ((close u).erase s).sum = _ ∧ 0 < s.card ∧ Nonvoid ((close u).erase s)
  exact ⟨by rw [← Multiset.sum_cons, Multiset.cons_erase hs,hv.1], hv.2 _ hs,
    fun t ht => hv.2 _ (Multiset.mem_of_mem_erase ht)⟩

theorem mass (ha : a ∈ P.marked) : a.1.card + a.2.sum.card = P.size := by
  rw [← Multiset.card_add, (valid_mark ha).1, size]

theorem project_realize (P : Pack) (hb : 0 < b) (h : Fit ρ b P.labels) :
    project b (P.realize ρ).U = over P.cuts (fun a =>
      ((close a).map (fun s => p s.card)).prod) := by
  rw [realize_U, over_hom]
  refine over_congr fun a ha => ?_
  have ht : Fit ρ b (close a).sum := by rwa [(valid ha).1]
  rw [sealed, map_multiset_prod, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun s hs =>
    Fit.projection hb (ht.inside hs))

theorem project_flat (P : Pack) (B : RTree) (h : P.Good B.order) :
    project B.order P.flat.U = P.shape.U := by
  rw [← P.realize_id, project_realize P B.order_pos (ρ:=id) h, ← project_decorate B P.shape,
    ← realize_ref, project_realize P B.order_pos (Fit.ref B P.labels)]

theorem compare (P : Pack) (B : RTree) (h : P.Good B.order) (hm : P.flat.U ∈ AlgebraOf B) :
    (P.realize id).U = (P.realize (fun _ => B)).U := by
  rw [realize_id, realize_ref, decorate_U, ← project_flat P B h, test_of_member B hm]

theorem edge_spec {z : Bag × Bag} (hz : z ∈ P.edges) :
    z.1 + z.2 = P.labels ∧ 0 < z.1.card ∧ 0 < z.2.card := by
  induction P generalizing z with
  | atom A => simp [edges] at hz
  | join P Q hp hq =>
    simp only [edges, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_map] at hz
    rcases hz with rfl|⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
    · exact ⟨rfl, P.size_pos, Q.size_pos⟩
    · obtain ⟨he,hl,hr⟩ := hp ht
      simp only [labels,Multiset.card_add]
      rw [add_right_comm, he]
      exact ⟨rfl, by omega,hr⟩
    obtain ⟨he,hl,hr⟩ := hq ht
    simp only [labels,Multiset.card_add]
    rw [add_assoc,he]
    exact ⟨rfl,by omega,hr⟩

theorem link_spec {z : Bag × Bag} (hz : z ∈ P.links) :
    z.1 + z.2 = P.labels ∧ 0 < z.1.card ∧ 0 < z.2.card := by
  rcases Multiset.mem_add.mp hz with h|h
  · exact edge_spec h
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨h,hl,hr⟩ := edge_spec ht
  exact ⟨(add_comm _ _).trans h,hr,hl⟩

theorem link_size {z : Bag × Bag} (hz : z ∈ P.links) :
    z.1.card + z.2.card = P.size := by
  rw [← Multiset.card_add,(link_spec hz).1,size]

theorem side_spec {i : ℕ} (hs : s ∈ P.sides i) :
    ∃ t, s + t = P.labels ∧ t.card = i := by
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hs
  obtain ⟨hl,hc⟩ := Multiset.mem_filter.mp hz
  exact ⟨_,(link_spec hl).1,hc⟩

theorem side_size {i : ℕ} (hs : s ∈ P.sides i) : s.card + i = P.size := by
  obtain ⟨t,ht,rfl⟩ := side_spec hs
  rw [← Multiset.card_add,ht,size]

end Pack
end StanleyRed.Decoration
