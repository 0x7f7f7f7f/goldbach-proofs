import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Pack

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! Sharpness of the divisibility count at a balanced root gives a genuine
one-port tiling. No tiling certificate is assumed. -/
noncomputable section
namespace StanleyRed.Decoration
open RTree

theorem score_lt (b : ℕ) (x : RTree) : b * score b x < x.order := by
  induction x using graft_induction with
  | h => simp [score_node]
  | k x y hx hy =>
    rw [score_graft, order_graftR, Nat.mul_add, Nat.mul_add]
    split
    · rename_i h
      obtain ⟨k,hk⟩ := h
      rw [hk] at hy ⊢
      have h' := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (lt_of_mul_lt_mul_left' hy))
      rw [Nat.mul_succ] at h'
      rw [Nat.mul_one]
      omega
    rw [Nat.mul_zero]
    omega

theorem score_mul (b : ℕ) (x : RTree) (h : b ∣ x.order) :
    b * (score b x + 1) ≤ x.order := by
  obtain ⟨k,e⟩ := h
  have h' := score_lt b x
  rw [e] at h' ⊢
  exact Nat.mul_le_mul_left b (Nat.succ_le_of_lt (lt_of_mul_lt_mul_left' h'))

theorem clean_graft {b : ℕ} {x y : RTree} (h : Clean b (graftR x y)) :
    Clean b x ∧ Clean b y := by
  constructor
  · intro z hz
    apply h
    induction hz with
    | child hm => exact Far.child (by simp [graftR,hm])
    | down _ hm ih => exact ih.down hm
  intro z hz
  apply h
  induction hz with
  | child hm => exact (Far.child (y:=y) (by simp [graftR])).down hm
  | down _ hm ih => exact ih.down hm

theorem no_big_branch {b : ℕ} (x : RTree) (h : ∀ y ∈ x.children, y.order < b) :
    score b x = 0 := by
  have hh := score_node b x.children
  rw [node_children] at hh
  rw [hh]
  suffices ∀ s : Bag, (∀ y ∈ s, y.order < b) →
      (s.map fun y => score b y + if b ∣ y.order then 1 else 0).sum = 0 from
    this x.children h
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s hs =>
    intro h'
    have hy := h' y (by simp)
    have he : score b y = 0 := by
      by_contra hn
      have hlt := score_lt b y
      have hge := Nat.mul_le_mul_left b (Nat.one_le_iff_ne_zero.mpr hn)
      rw [Nat.mul_one] at hge
      omega
    rw [Multiset.map_cons, Multiset.sum_cons, he,
      ite_eq_right (fun hd => hy.not_ge (Nat.le_of_dvd y.order_pos hd)),
      hs (fun z hz => h' z (by simp [hz]))]

namespace Pack

theorem good_join {P Q : Pack} {b : ℕ} :
    (join P Q).Good b ↔ P.Good b ∧ Q.Good b := by
  simp only [Good, labels, Multiset.mem_add]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx),fun y hy => h y (.inr hy)⟩,
    fun ⟨a,c⟩ y hy => hy.elim (a y) (c y)⟩

theorem shape_order (P : Pack) : P.shape.order = P.size := by
  induction P with
  | atom => simp [shape]
  | join P Q hp hq => rw [shape, order_graftR, hp, hq, size_join]

theorem Good.order {P : Pack} {b : ℕ} (h : P.Good b) : P.flat.order = b * P.size := by
  induction P with
  | atom A => simpa [flat] using h A (by simp [labels])
  | join P Q hp hq =>
    rw [flat, order_graftR, hp (good_join.mp h).1, hq (good_join.mp h).2,
      size_join, Nat.mul_add]

theorem uniform {P : Pack} {B : RTree} (h : ∀ A ∈ P.labels, A = B) :
    P.flat = decorate B P.shape := by
  induction P with
  | atom A => simpa [flat,shape] using h A (by simp [labels])
  | join P Q hp hq =>
    rw [flat, shape, decorate_graftR, hp (fun a ha => h a (by simp [labels,ha])),
      hq (fun a ha => h a (by simp [labels,ha]))]

end Pack

theorem tile_clean {b : ℕ} (x : RTree) (hc : Clean b x) (hd : b ∣ x.order)
    (he : x.order = b * (score b x + 1)) :
    ∃ P : Pack, P.Good b ∧ P.flat = x := by
  suffices ∀ m : ℕ, ∀ z : RTree, z.order < m → Clean b z → b ∣ z.order →
      z.order = b * (score b z + 1) → ∃ P : Pack, P.Good b ∧ P.flat = z from
    this _ x (Nat.lt_succ_self _) hc hd he
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro z hm hz hdz hez
    by_cases h : ∀ y ∈ z.children, y.order < b
    · rw [no_big_branch z h, Nat.zero_add, Nat.mul_one] at hez
      exact ⟨.atom z,by simp [Pack.Good, Pack.labels, hez],rfl⟩
    push Not at h
    obtain ⟨u,hu,hs⟩ := h
    have hdu := hz u (.child hu) hs
    obtain ⟨s,hs'⟩ := Multiset.exists_cons_of_mem hu
    let v := node s
    have eq : z = graftR v u := by rw [graftR, show v.children = s from children_node s,
      ← hs', node_children]
    rw [eq] at hz hdz hez hm ⊢
    rw [order_graftR] at hdz hez hm
    rw [score_graft, ite_eq_left hdu, Nat.mul_add, Nat.mul_add, Nat.mul_add,
      Nat.mul_one] at hez
    have hdv : b ∣ v.order := (Nat.dvd_add_iff_left hdu).mpr hdz
    have h₁ := score_mul b v hdv
    have h₂ := score_mul b u hdu
    have h₃ := u.order_pos
    have h₄ := v.order_pos
    rw [Nat.mul_add, Nat.mul_one] at h₁ h₂
    obtain ⟨P,hP,eP⟩ := ih v (by omega) (clean_graft hz).1 hdv
      (by rw [Nat.mul_add, Nat.mul_one]; omega)
    obtain ⟨Q,hQ,eQ⟩ := ih u (by omega) (clean_graft hz).2 hdu
      (by rw [Nat.mul_add, Nat.mul_one]; omega)
    exact ⟨P.join Q, Pack.good_join.mpr ⟨hP,hQ⟩, by rw [Pack.flat, eP, eQ]⟩

theorem tile_of_member (B x : RTree) {N : ℕ} (hn : x.order = B.order * N)
    (hm : x.U ∈ AlgebraOf B) :
    ∃ P : Pack, P.Good B.order ∧ P.size = N ∧ ReRoot x P.flat := by
  obtain ⟨y,hy,hb⟩ := balance x
  have hh : y.U ∈ AlgebraOf B := hy.equal_U ▸ hm
  have he : y.order = B.order * N := (same_order hy).symm.trans hn
  have hd : B.order ∣ y.order := ⟨N,he⟩
  obtain ⟨P,hP,rfl⟩ := tile_clean y (clean_of_member B y hb hd hh) hd
    (by rw [score_of_member B y he hh,he])
  exact ⟨P,hP,Nat.eq_of_mul_eq_mul_left B.order_pos (hP.order.symm.trans he),hy⟩

end StanleyRed.Decoration
