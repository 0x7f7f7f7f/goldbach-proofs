import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part02
import Conjectures.ArxivProblems.FourHomogeneous.Part03
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part05
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part07
import Conjectures.ArxivProblems.FourHomogeneous.Part08
import Conjectures.ArxivProblems.FourHomogeneous.Part13
import Conjectures.ArxivProblems.FourHomogeneous.Part16

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- CrownDef -/
section
namespace Chroma
open Finset

def sixFold : Table := [[1,5],[0,3],[3,4],[1,2,4],[2,3,5],[0,4]]

namespace Frame
variable {V : Type} [DecidableEq V]

def NoThree (G : Frame V) : Prop :=
  ∀ S ⊆ G.verts, 4 ≤ S.card → 4 ≤ (G.verts \ S).card → 4 ≤ G.cross S

def SmallFour (G : Frame V) : Prop :=
  ∀ S ⊆ G.verts, 6 ≤ S.card → S.card ≤ 12 → G.cross S = 4 →
    (G.restrict S).Has sixFold ∧ 14 ≤ (G.verts \ S).card

structure Crown (G : Frame V) : Prop where
  least : G.Least
  cubic : G.Cubic
  linked : G.Linked 3
  below : G.Below
  three : G.NoThree

theorem Crown.shade {G : Frame V} (h : G.Crown) {S : Finset V} (hs : S ⊂ G.verts) :
    (G.restrict S).Shade :=
  h.below.proper (fun T ht hn => (h.linked T ht hn).trans (G.cross_le_boundary _)) hs

end Frame
end Chroma
end

/- QuadSide -/
section
/-! The induced side of a four-edge cut.  The boundary condition rules
out bridges as soon as the side is too large to be two triangles. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V}

structure FourSide (H : Frame V) : Prop where
  linked : H.Linked 1
  degree : ∀ x ∈ H.verts, 2 ≤ (H.nb x).card
  holes : H.holes = 4
  bound : ∀ T ⊆ H.verts, 4 ≤ T.card → 4 ≤ H.boundary T

theorem Crown.four_side (h : G.Crown) (hs : S ⊆ G.verts)
    (ha : 6 ≤ S.card) (hb : 4 ≤ (G.verts \ S).card) (he : G.cross S = 4) :
    (G.restrict S).FourSide := by
  have hh : (G.restrict S).holes = 4 := by
    rw [G.holes_restrict hs, h.cubic.boundary hs, he]
  have hu : ∀ T ⊆ (G.restrict S).verts, 4 ≤ T.card → 4 ≤ (G.restrict S).boundary T := by
    rw [G.restrict_verts hs]
    intro T ht hn
    rw [G.boundary_restrict ht, h.cubic.boundary (ht.trans hs)]
    exact h.three T (ht.trans hs) hn
      (hb.trans (card_le_card (sdiff_subset_sdiff (Subset.refl _) ht)))
  refine ⟨h.linked.restrict_small_cross hs (by omega), ?_, hh, hu⟩
  intro x hx
  have ht := singleton_subset_iff.mpr hx
  have hm := (G.restrict S).boundary_compl ht
  rw [(G.restrict S).boundary_single, (G.restrict S).cross_single, hh] at hm
  have hn := hu ((G.restrict S).verts \ {x}) sdiff_subset (by
    rw [card_sdiff_of_subset ht, card_singleton, G.restrict_verts hs]
    omega)
  omega

theorem FourSide.out_degree (h : (G.restrict S).FourSide) (hs : S ⊆ G.verts) :
    ∀ x ∈ S, (G.nb x \ S).card ≤ 1 := by
  intro x hx
  have hd := h.degree x (mem_inter.mpr ⟨hs hx, hx⟩)
  rw [G.restrict_nb hx] at hd
  have := card_sdiff_add_card_inter (G.nb x) S
  have := G.bound x
  omega

theorem Crown.portCut_four (h : G.Crown) (hs : S ⊆ G.verts)
    (ha : 6 ≤ S.card) (hb : 6 ≤ (G.verts \ S).card) (he : G.cross S = 4) :
    ∃ a b : Fin 4 → V, G.PortCut S a b := by
  have hl := h.four_side hs ha (by omega) he
  have hr := h.four_side sdiff_subset hb (by rw [Finset.sdiff_sdiff_eq_self hs]; omega)
    ((G.cross_compl hs).trans he)
  exact G.portCut_of_cross hs he (hl.out_degree hs) (hr.out_degree sdiff_subset)
    fun _ _ hx hy _ => ⟨h.cubic _ (hs hx), h.cubic _ (G.sub hy)⟩

theorem PortCut.of_order {n : ℕ} {a b c : Fin n → V} (h : G.PortCut S a b)
    (hc : G.Cubic) (hi : Function.Injective c) (hm : ∀ i, c i ∈ S)
    (hd : ∀ i, ((G.restrict S).nb (c i)).card = 2) :
    ∃ d, G.PortCut S c d := by
  have hp (i : Fin n) : ∃ j, c i = a j := by
    by_contra! hn
    have he := h.full_else hc (c i) (mem_inter.mpr ⟨h.sub (hm i), hm i⟩) hn
    rw [hd] at he
    contradiction
  choose t ht using hp
  have hit : Function.Injective t := fun i j e => hi
    ((ht i).trans ((congrArg a e).trans (ht j).symm))
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective t (Finite.injective_iff_bijective.mp hit)
  have he : c = a ∘ σ := funext ht
  rw [he]
  exact ⟨_, h.reindex σ⟩

theorem Crown.portCut_four_of_order (h : G.Crown) (hs : S ⊆ G.verts)
    (ha : 6 ≤ S.card) (hb : 6 ≤ (G.verts \ S).card) (he : G.cross S = 4)
    {a : Fin 4 → V} (hi : Function.Injective a) (hm : ∀ i, a i ∈ S)
    (hd : ∀ i, ((G.restrict S).nb (a i)).card = 2) :
    ∃ b, G.PortCut S a b := by
  obtain ⟨_, _, cut⟩ := h.portCut_four hs ha hb he
  exact cut.of_order h.cubic hi hm hd

theorem boundary_small_ge (H : Frame V) (hn : S.Nonempty) (hs : S.card ≤ 3) :
    3 ≤ H.boundary S := by
  have hpos := card_pos.mpr hn
  calc
    3 ≤ ∑ _ ∈ S, (4 - S.card) := by
      rw [sum_const, smul_eq_mul]
      interval_cases S.card <;> decide
    _ ≤ H.boundary S := by
      refine sum_le_sum fun x hx => ?_
      have ht : H.nb x ∩ S ⊆ S.erase x := fun y hy =>
        mem_erase.mpr ⟨(H.ne (mem_inter.mp hy).1).symm, (mem_inter.mp hy).2⟩
      have hc := card_le_card ht
      rw [card_erase_of_mem hx] at hc
      omega

theorem FourSide.p3 (h : H.FourSide) : H.P3 := by
  intro T ht hn
  by_cases he : 4 ≤ T.card
  · exact le_trans (by decide : 3 ≤ 4) (h.bound T ht.1 he)
  exact H.boundary_small_ge hn (by omega)

theorem FourSide.linked_two (h : H.FourSide) (hn : 8 ≤ H.verts.card) : H.Linked 2 := by
  intro T ht he
  obtain ⟨x, hx, hx'⟩ := not_subset.mp ht.2
  have ht' : H.verts \ T ⊂ H.verts := by
    obtain ⟨y, hy⟩ := he
    exact ⟨sdiff_subset, fun e => (mem_sdiff.mp (e (ht.1 hy))).2 hy⟩
  have hm := h.p3 T ht he
  have hm' := h.p3 _ ht' ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩⟩
  have hb := H.boundary_compl ht.1
  rw [h.holes] at hb
  have hc := card_sdiff_add_card_eq_card ht.1
  by_cases hu : 4 ≤ T.card
  · have := h.bound _ ht.1 hu
    omega
  have := h.bound _ ht'.1 (by omega)
  omega

end Chroma.Frame
end

/- QuadShift -/
section
/-! Moving two adjacent ports through a matching cut preserves its order.
The absence of a nontrivial three-edge cut then prevents any port on the
large side from having two port neighbours. -/
namespace Chroma.Frame.PortCut
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {n : ℕ} {a b : Fin n → V} {i j k : Fin n}

theorem right_inter_eq (h : G.PortCut S a b) (i : Fin n) :
    G.nb (b i) ∩ S = {a i} := by
  ext x
  rw [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hx, hm⟩
    obtain ⟨t, e, et⟩ := h.only hm (G.symm hx) (mem_sdiff.mp (h.right i)).2
    exact e.trans (congrArg a (h.injB et).symm)
  · rintro rfl
    exact ⟨G.symm (h.adj i), h.left i⟩

theorem shift_right (h : G.PortCut S a b) (he : b j ∈ G.nb (b i)) :
    insert (b j) (insert (b i) S) ⊆ G.verts ∧
    (insert (b j) (insert (b i) S)).card = S.card + 2 ∧
    G.cross (insert (b j) (insert (b i) S)) = n := by
  obtain ⟨hi, hi'⟩ := mem_sdiff.mp (h.right i)
  obtain ⟨hj, hj'⟩ := mem_sdiff.mp (h.right j)
  have hn : b j ∉ insert (b i) S := fun e => (mem_insert.mp e).elim (G.ne he).symm hj'
  refine ⟨insert_subset hj (insert_subset hi h.sub), ?_, ?_⟩
  · rw [card_insert_of_notMem hn, card_insert_of_notMem hi']
  have h₁ := G.cross_insert_balance h.sub hi hi'
  have h₂ := G.cross_insert_balance (insert_subset hi h.sub) hj hn
  have ht : G.nb (b j) ∩ insert (b i) S = insert (b i) (G.nb (b j) ∩ S) := by
    ext x
    rw [mem_inter, mem_insert, mem_insert, mem_inter]
    constructor
    · rintro ⟨hx, rfl | hm⟩
      · exact .inl rfl
      · exact .inr ⟨hx, hm⟩
    · rintro (rfl | ⟨hx, hm⟩)
      · exact ⟨G.symm he, .inl rfl⟩
      · exact ⟨hx, .inr hm⟩
  have hne : b i ≠ a j := fun e => hi' (e.symm ▸ h.left j)
  rw [h.right_inter_eq, card_singleton, h.right3, h.count] at h₁
  rw [ht, h.right_inter_eq, card_pair hne, h.right3] at h₂
  omega

variable {a b : Fin 4 → V} {i j k : Fin 4}

theorem extend_right (h : G.PortCut S a b) (he : b j ∈ G.nb (b i)) :
    ∃ T ⊆ G.verts, T.card = S.card + 2 ∧ G.cross T = 4 :=
  ⟨_, h.shift_right he⟩

theorem no_two_right (h : G.PortCut S a b) (hc : G.Crown)
    (ha : 6 ≤ S.card) (hb : 8 ≤ (G.verts \ S).card) (hne : j ≠ k) :
    ¬ (b j ∈ G.nb (b i) ∧ b k ∈ G.nb (b i)) := by
  rintro ⟨hj, hk⟩
  let T := insert (b j) (insert (b i) S)
  obtain ⟨ht, hn, he⟩ : T ⊆ G.verts ∧ T.card = S.card + 2 ∧ G.cross T = 4 :=
    h.shift_right hj
  obtain ⟨hv, hv'⟩ := mem_sdiff.mp (h.right k)
  have hnk : b k ∉ T := fun e => (mem_insert.mp e).elim (h.injB.ne hne.symm)
    (fun e' => (mem_insert.mp e').elim (G.ne hk).symm hv')
  have hi := (mem_sdiff.mp (h.right i)).2
  have hne' : b i ≠ a k := fun e => hi (e.symm ▸ h.left k)
  have hm : {b i, a k} ⊆ G.nb (b k) ∩ T := insert_subset
    (mem_inter.mpr ⟨G.symm hk, mem_insert_of_mem (mem_insert_self _ _)⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr
      ⟨G.symm (h.adj k), mem_insert_of_mem (mem_insert_of_mem (h.left k))⟩))
  have hd := card_le_card hm
  rw [card_pair hne'] at hd
  have hs := insert_subset hv ht
  have ho := card_insert_of_notMem hnk
  have := card_sdiff_add_card_eq_card h.sub
  have := card_sdiff_add_card_eq_card hs
  have := hc.three _ hs (by omega) (by omega)
  have := G.cross_insert_balance ht hv hnk
  have := h.right3 k
  omega

end Chroma.Frame.PortCut
end

/- QuadEdgeBound -/
section
/-! A linear restriction on the lengths of any collection of arms
whose endpoints lie in the chosen set of joints. -/
namespace Chroma.Board.QuadMark
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {v p : ℕ → V} {P : Board} {k : ℕ}

def demand (n : ℕ) : ℕ := if 4 ≤ n then 4 else 3

private theorem boundary_bound (hs : G.FourSide) {S Z : Finset V} (hS : S ⊆ G.verts)
    (hne : S.Nonempty) (hz : ∀ a ∈ Z, a ∈ G.verts ∧ 2 ≤ (G.nb a ∩ S).card) :
    demand S.card + (S.sigma fun x => G.nb x ∩ (S ∪ Z)).card ≤ 3 * S.card + Z.card := by
  let U := S ∪ Z
  let f := fun x => 3 - (G.nb x ∩ U).card
  have hu : U ⊆ G.verts := union_subset hS fun x hx => (hz x hx).1
  have hsu : S ⊆ U := subset_union_left
  have hm : demand S.card ≤ G.boundary U := by
    unfold demand
    have := card_le_card hsu
    by_cases he : 4 ≤ U.card
    · have := hs.bound U hu he
      split <;> omega
    have := G.boundary_small_ge (hne.mono hsu) (by omega)
    split <;> omega
  have hZ : ∑ a ∈ Z, f a ≤ Z.card := by
    calc
      _ ≤ ∑ _ ∈ Z, (1 : ℕ) := by
        refine sum_le_sum fun a ha => ?_
        have : 2 ≤ (G.nb a ∩ U).card :=
          (hz a ha).2.trans (card_le_card (inter_subset_inter (Subset.refl _) hsu))
        unfold f
        omega
      _ = _ := by simp
  have he : (∑ x ∈ S, f x) + (S.sigma fun x => G.nb x ∩ U).card = 3 * S.card := by
    rw [card_sigma,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ S, (3 : ℕ) := by
        refine sum_congr rfl fun a _ => Nat.sub_add_cancel ?_
        exact (card_le_card inter_subset_left).trans (G.bound a)
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  have hi : (∑ x ∈ U, f x) + (∑ x ∈ S ∩ Z, f x) =
      (∑ x ∈ S, f x) + ∑ x ∈ Z, f x := sum_union_inter
  change demand S.card ≤ ∑ x ∈ U, f x at hm
  change demand S.card + (S.sigma fun x => G.nb x ∩ U).card ≤ _
  omega

variable (h : P.Chart R v p)
include h

private theorem ends_zero (hk : k < 3*P.size) (ht : P.span k = 0) :
    p k = v (P.mate k/3) := by
  have he := R.head (h.joint (by omega)) (h.port_mem hk)
  rw [← h.width _ hk,Frame.Routes.width,List.length_eq_zero_iff] at ht
  rw [ht,List.headD_nil,h.dst _ hk] at he
  exact he.symm

private theorem ends_one (hk : k < 3*P.size) (ht : P.span k = 1) :
    p (P.mate k) = p k := by
  have he := R.head (h.joint (by omega)) (h.port_mem hk)
  rw [← h.width _ hk,Frame.Routes.width,List.length_eq_one_iff] at ht
  obtain ⟨a,ha⟩ := ht
  rw [ha,List.headD_cons] at he
  rw [← h.back _ hk,Frame.Routes.back,ha]
  exact he

private theorem exits_bound {S U : Finset V} {D : Finset ℕ}
    (hd : ∀ k ∈ D, k < 3*P.size ∧ k < P.mate k ∧
      v (k/3) ∈ S ∧ v (P.mate k/3) ∈ S ∧ p k ∈ U ∧ p (P.mate k) ∈ U) :
    2 * D.card ≤ (S.sigma fun x => G.nb x ∩ U).card := by
  have dis : Disjoint D (D.image P.mate) := by
    refine disjoint_left.mpr fun k hk ht => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have h₁ := (hd i hi).2.1
    have h₂ := (hd _ hk).2.1
    rw [h.mate_mate (hd i hi).1] at h₂
    omega
  have hin : Set.InjOn P.mate (↑D : Set ℕ) := by
    intro i hi j hj e
    exact (h.mate_mate (hd i hi).1).symm.trans
      ((congrArg P.mate e).trans (h.mate_mate (hd j hj).1))
  have e : (D ∪ D.image P.mate).card = 2 * D.card := by
    rw [card_union_of_disjoint dis,card_image_of_injOn hin,two_mul]
  have eh : ∀ k ∈ D ∪ D.image P.mate, k < 3*P.size ∧ v (k/3) ∈ S ∧ p k ∈ U := by
    intro k hk
    rcases mem_union.mp hk with hk|hk
    · obtain ⟨h₁,_,h₂,_,h₃,_⟩ := hd k hk
      exact ⟨h₁,h₂,h₃⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    obtain ⟨h₁,_,_,h₂,_,h₃⟩ := hd j hj
    exact ⟨h.bound _ h₁,h₂,h₃⟩
  rw [← e]
  refine card_le_card_of_injOn (fun k => ⟨v (k/3),p k⟩) ?_ ?_
  · intro k hk
    obtain ⟨hu,hv,hp⟩ := eh k hk
    exact mem_sigma.mpr ⟨hv,mem_inter.mpr ⟨h.port_mem hu,hp⟩⟩
  · intro i hi j hj e
    exact h.port_inj (eh i hi).1 (eh j hj).1 (congrArg Sigma.fst e)
      (congrArg (fun z : Σ _ : V, V => z.2) e)

theorem edge_bound (hs : G.FourSide) {A C : Finset ℕ}
    (hn : A.Nonempty) (ha : A ⊆ range P.size)
    (hc : ∀ k ∈ C, k < 3*P.size ∧ k < P.mate k ∧ k/3 ∈ A ∧ P.mate k/3 ∈ A) :
    demand A.card + 2*C.card ≤ 3*A.card + ∑ k ∈ C, P.span k := by
  let S := A.image v
  let H := C.filter fun k => P.span k = 1
  let Z := H.image p
  let D := C.filter fun k => P.span k ≤ 1
  have hS : S ⊆ G.verts := by
    intro a ha'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha'
    exact (mem_filter.mp (h.joint (mem_range.mp (ha hi)))).1
  have hZ : ∀ a ∈ Z, a ∈ G.verts ∧ 2 ≤ (G.nb a ∩ S).card := by
    intro a ha'
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha'
    obtain ⟨hk,ht⟩ := mem_filter.mp hk
    obtain ⟨hk,_,hu,hv⟩ := hc k hk
    have e := h.port_mem (h.bound k hk)
    rw [ends_one h hk ht] at e
    have ne : v (k/3) ≠ v (P.mate k/3) :=
      fun eq => h.mate_ne hk (h.inj (ha hv) (ha hu) eq.symm)
    refine ⟨G.sub (h.port_mem hk),?_⟩
    rw [← card_pair ne]
    exact card_le_card (insert_subset
      (mem_inter.mpr ⟨G.symm (h.port_mem hk),mem_image_of_mem v hu⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨G.symm e,mem_image_of_mem v hv⟩)))
  have hi := boundary_bound hs hS (hn.image v) hZ
  have ht : 2 * D.card ≤ (S.sigma fun x => G.nb x ∩ (S ∪ Z)).card := by
    apply exits_bound h
    intro k hk
    obtain ⟨hk,hm⟩ := mem_filter.mp hk
    obtain ⟨hk',ho,hu,hv⟩ := hc k hk
    refine ⟨hk',ho,mem_image_of_mem v hu,mem_image_of_mem v hv,?_⟩
    rcases Nat.eq_or_lt_of_le hm with hm|hm
    · have hz : p k ∈ Z := mem_image_of_mem p (mem_filter.mpr ⟨hk,hm⟩ : k ∈ H)
      rw [ends_one h hk' hm]
      exact ⟨mem_union_right _ hz,mem_union_right _ hz⟩
    · have h₀ : P.span k = 0 := by omega
      rw [ends_zero h hk' h₀,ends_zero h (h.bound _ hk') ((h.span_mate hk').trans h₀),
        h.mate_mate hk']
      exact ⟨mem_union_left _ (mem_image_of_mem v hv),mem_union_left _ (mem_image_of_mem v hu)⟩
  have hsc : S.card = A.card := card_image_of_injOn (h.inj.mono ha)
  rw [hsc] at hi
  have hzc : Z.card ≤ H.card := card_image_le
  have hx : (∑ k ∈ C, (2 + if P.span k = 1 then 1 else 0)) ≤
      ∑ k ∈ C, (P.span k + if P.span k ≤ 1 then 2 else 0) := by
    refine sum_le_sum fun i _ => ?_
    split <;> split <;> omega
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one] at hx
  change C.card * 2 + H.card ≤ (∑ k ∈ C, P.span k) + D.card * 2 at hx
  omega

end Chroma.Board.QuadMark
end

/- QuadCost -/
section
/-! The selected chart minimizes the numerical word containing the
length of each arm at both endpoints. Every relabelling therefore gives
a linear inequality in the arm lengths. -/
namespace Chroma.Board.QuadMark
open Finset

def sites (P : Board) : Finset ℕ :=
  (range (3*P.size)).filter fun k => k < P.mate k

def cost (P : Board) (w : ℕ → ℕ) : ℕ :=
  ∑ k ∈ range (3*P.size), w k * volume k

def price (P : Board) (g : ℕ → ℕ) (k : ℕ) : ℕ :=
  volume (g k) + volume (g (P.mate k))

def Move (P : Board) (f g : ℕ → ℕ) : Prop :=
  (∀ i < P.size, f (3*i) / 3 < P.size ∧ g (3*(f (3*i)/3))/3 = i) ∧
  ∀ k < 3*P.size, f k < 3*P.size ∧ f k/3 = f (3*(k/3))/3 ∧
    P.mate k < 3*P.size ∧ P.mate (f k) = f (P.mate k) ∧ g (f k) = k

instance (P : Board) (f g : ℕ → ℕ) : Decidable (Move P f g) := by
  unfold Move
  infer_instance

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {P : Board} {v p : ℕ → V} {w f g : ℕ → ℕ}

def Least (R : G.Routes) (P : Board) (w : ℕ → ℕ) : Prop :=
  ∀ u, ({P with span := u} : Board).Occurs R → cost P w ≤ cost P u

theorem least_exists (ho : ∃ u, ({P with span := u} : Board).Occurs R) :
    ∃ w, ({P with span := w} : Board).Occurs R ∧ Least R P w := by
  classical
  let A := fun n => ∃ u, ({P with span := u} : Board).Occurs R ∧ cost P u = n
  have ha : ∃ n, A n := by
    obtain ⟨u,hu⟩ := ho
    exact ⟨_,u,hu,rfl⟩
  obtain ⟨w,hw,he⟩ := Nat.find_spec ha
  exact ⟨w,hw,fun u hu => he.le.trans (Nat.find_min' ha ⟨u,hu,rfl⟩)⟩

variable (h : ({P with span := w} : Board).Chart R v p)
include h

theorem prices (g : ℕ → ℕ) :
    (∑ k ∈ sites P, w k * price P g k) =
    ∑ k ∈ range (3*P.size), w k * volume (g k) := by
  let T := range (3*P.size)
  let b := fun i => i < P.mate i
  have he : (∑ k ∈ T.filter b, w k * volume (g (P.mate k))) =
      ∑ k ∈ T.filter (fun i => ¬b i), w k * volume (g k) := by
    apply sum_bij (fun i _ => P.mate i)
    · intro i hi
      obtain ⟨hi,ho⟩ := mem_filter.mp hi
      replace hi := mem_range.mp hi
      refine mem_filter.mpr ⟨mem_range.mpr (h.bound i hi),?_⟩
      change ¬P.mate i < P.mate (P.mate i)
      have hh : P.mate (P.mate i) = i := h.mate_mate hi
      rw [hh]
      exact not_lt.mpr (le_of_lt ho)
    · intro i hi j hj e
      exact (h.mate_mate (mem_range.mp (mem_filter.mp hi).1)).symm.trans
        ((congrArg P.mate e).trans (h.mate_mate (mem_range.mp (mem_filter.mp hj).1)))
    · intro i hi
      obtain ⟨hi,ho⟩ := mem_filter.mp hi
      replace hi := mem_range.mp hi
      have hh : P.mate (P.mate i) = i := h.mate_mate hi
      refine ⟨P.mate i,mem_filter.mpr ⟨mem_range.mpr (h.bound i hi),?_⟩,hh⟩
      change P.mate i < P.mate (P.mate i)
      rw [hh]
      exact lt_of_le_of_ne (not_lt.mp ho) fun e => h.mate_ne hi (congrArg (· / 3) e)
    · intro i hi
      have ht : w (P.mate i) = w i := h.span_mate (mem_range.mp (mem_filter.mp hi).1)
      rw [ht]
  have hx := sum_filter_add_sum_filter_not T b (fun k => w k * volume (g k))
  rw [← he] at hx
  simp only [price,mul_add,sum_add_distrib]
  exact hx

theorem move_cost (hl : Least R P w) (hm : Move P f g) :
    cost P w ≤ ∑ k ∈ sites P, w k * price P g k := by
  let j := fun i => f (3*i)/3
  have hi : Set.InjOn j (↑(range P.size) : Set ℕ) := by
    intro a ha b hb e
    exact (hm.1 _ (mem_range.mp ha)).2.symm.trans
      ((congrArg (fun i => g (3*i)/3) e).trans (hm.1 _ (mem_range.mp hb)).2)
  have hj : Set.InjOn f (↑(range (3*P.size)) : Set ℕ) := by
    intro a ha b hb e
    exact (hm.2 _ (mem_range.mp ha)).2.2.2.2.symm.trans
      ((congrArg g e).trans (hm.2 _ (mem_range.mp hb)).2.2.2.2)
  have hh := h.reindex ({P with span := w ∘ f} : Board) j f rfl
    (fun i hi => (hm.1 i hi).1) hi (fun k hk => by
      obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hm.2 k hk
      exact ⟨h₁,h₂,h₃,h₄,rfl⟩) hj
  rw [prices h]
  apply (hl _ ⟨_,_,hh⟩).trans_eq
  have sub : (range (3*P.size)).image f ⊆ range (3*P.size) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (hm.2 _ (mem_range.mp hk)).1
  have he := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn hj])
  unfold cost
  conv_rhs => rw [← he,sum_image hj]
  refine sum_congr rfl fun i hi => ?_
  rw [(hm.2 i (mem_range.mp hi)).2.2.2.2]
  rfl

private theorem width_lt_four (hs : G.FourSide) (ht : ∑ k ∈ sites P, w k = 4)
    (hj : G.joints.Nonempty) {k : ℕ} (hk : k < 3*P.size) : w k < 4 := by
  have hm : 2 ≤ ((sites P).filter fun i => w i ≠ 0).card := by
    rw [sites,filter_filter]
    exact h.two_marked_arms hs.p3 (by rw [hs.holes]; decide) hj
  have one (i : ℕ) (hi : i ∈ sites P) : w i < 4 := by
    by_contra! he
    have hn : (∑ j ∈ (sites P).erase i, w j) = 0 := by
      have := sum_erase_add _ w hi
      omega
    have hu : (sites P).filter (fun j => w j ≠ 0) ⊆ {i} := by
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      apply mem_singleton.mpr
      by_contra hne
      have := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne,hj⟩)
      omega
    have := card_le_card hu
    rw [card_singleton] at this
    omega
  rcases lt_trichotomy k (P.mate k) with he | he | he
  · exact one _ (mem_filter.mpr ⟨mem_range.mpr hk,he⟩)
  · exact (h.mate_ne hk (congrArg (· / 3) he.symm)).elim
  have hm : w (P.mate k) = w k := h.span_mate hk
  have hx : P.mate (P.mate k) = k := h.mate_mate hk
  rw [← hm]
  exact one _ (mem_filter.mpr ⟨mem_range.mpr (h.bound _ hk),by rwa [hx]⟩)

theorem cost_occurs (hs : G.FourSide) (ht : ∑ k ∈ sites P, w k = 4)
    (hj : G.joints.Nonempty) :
    ({P with span := bitPair (cost P w)} : Board).Occurs R := by
  have hw : ∀ k < 3*P.size, w k < 4 := fun _ hk => width_lt_four h hs ht hj hk
  have eq : ∀ i ≤ 3*P.size, (∑ k ∈ range i, w k * volume k) = fromPairs w i := by
    intro i
    induction i with
    | zero => simp [fromPairs]
    | succ i ih =>
      intro hi
      rw [sum_range_succ,fromPairs,ih (by omega),Nat.mod_eq_of_lt (hw i hi),mul_comm]
  refine ⟨v,p,h.verts,h.inj,h.row,h.bound,h.dst,h.back,fun k hk => ?_⟩
  refine (h.width k hk).trans ?_
  change w k = bitPair (cost P w) k
  rw [cost,eq _ le_rfl,fromPairs_apply _ _ _ hk,Nat.mod_eq_of_lt (hw _ hk)]

end Chroma.Board.QuadMark
end

/- QuadWeights -/
section
namespace Chroma.Board.QuadMark
open Finset

def chosen (n b : ℕ) := (range n).filter fun k => b.testBit k

def perm (b k : ℕ) := ((b >>> (5*k)) % 32) % 24

inductive Rule where
  | cut (a c b : ℕ)
  | move (f g : ℕ)

def Rule.Valid (P : Board) : Rule → Prop
  | .cut a c b =>
    let A := chosen P.size a
    let C := chosen (3*P.size) c
    0 < A.card ∧ 3*A.card + b ≤ demand A.card + 2*C.card ∧
      ∀ k ∈ C, k < P.mate k ∧ k/3 ∈ A ∧ P.mate k/3 ∈ A
  | .move f g => Move P (perm f) (perm g)

instance (P : Board) (r : Rule) : Decidable (r.Valid P) := by
  cases r <;> unfold Rule.Valid <;> infer_instance

def Rule.score (P : Board) (k : ℕ) : Rule → ℕ
  | .cut _ c b => 2^50 + (if c.testBit k then 4 else 0) - b
  | .move _ g => 2^50 + price P (perm g) k - price P id k

private theorem score_lt (r : Rule) (P : Board) (k : ℕ) : r.score P k < 2^51 := by
  cases r with
  | cut => rw [Rule.score]; split <;> omega
  | move f g =>
    have le (i : ℕ) : volume (perm g i) ≤ 4^23 :=
      Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
    have := le k
    have := le (P.mate k)
    rw [Rule.score,price]
    omega

def stack (P : Board) (k : ℕ) : List Rule → ℕ
  | [] => 0
  | r :: rs => r.score P k + 2^53 * stack P k rs

def required : List Rule → ℕ
  | [] => 0
  | _ :: rs => 2^52 ||| (required rs <<< 53)

private theorem layer {x y m : ℕ} (hx : 2^52 ≤ x) (hy : x < 2^53)
    (hm : y &&& m = m) :
    (x + 2^53*y) &&& (2^52 ||| (m <<< 53)) = 2^52 ||| (m <<< 53) := by
  have ht : (x + 2^53*y) >>> 53 = y := by
    rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hy,zero_add]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases h : (2^52 ||| (m <<< 53)).testBit i with
  | false => exact Bool.and_false _
  | true =>
    rw [Bool.and_true]
    rw [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
    rcases h with h|⟨hi,he⟩
    · subst i
      rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
      omega
    · have h₁ := congrArg (fun z => z.testBit (i-53)) ht
      have h₂ := congrArg (fun z => z.testBit (i-53)) hm
      rw [Nat.testBit_and,he,Bool.and_true] at h₂
      rw [Nat.testBit_shiftRight,show 53+(i-53)=i by omega] at h₁
      exact h₁.trans h₂

private theorem difference {s : Finset ℕ} {w : ℕ → ℕ} (a b : ℕ → ℕ)
    (hw : ∑ k ∈ s, w k = 4)
    (he : (∑ k ∈ s, w k * b k) ≤ ∑ k ∈ s, w k * a k) :
    2^52 ≤ ∑ k ∈ s, w k * (2^50 + a k - b k) := by
  have hx : (∑ k ∈ s, w k * (2^50 + a k)) ≤
      (∑ k ∈ s, w k * (2^50 + a k - b k)) + (∑ k ∈ s, w k * b k) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  simp only [mul_add,sum_add_distrib,← sum_mul,hw] at hx
  omega

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {P : Board} {v p : ℕ → V} {w : ℕ → ℕ}
  (h : ({P with span := w} : Board).Chart R v p)
  (hs : G.FourSide) (hl : Least R P w) (hw : ∑ k ∈ sites P, w k = 4)
include h hs hl hw

private theorem score_ge {r : Rule} (hr : r.Valid P) :
    2^52 ≤ ∑ k ∈ sites P, w k * r.score P k := by
  cases r with
  | move f g =>
    apply difference (price P (perm g)) (price P id) hw
    rw [prices h]
    exact move_cost h hl (show Move P (perm f) (perm g) from hr)
  | cut a c b =>
    apply difference (fun k => if c.testBit k then 4 else 0) (fun _ => b) hw
    let A := chosen P.size a
    let C := chosen (3*P.size) c
    obtain ⟨hn,hb,hc⟩ := hr
    have hh : demand A.card + 2*C.card ≤ 3*A.card + ∑ k ∈ C, w k :=
      edge_bound h hs (card_pos.mp hn) (filter_subset _ _)
        (fun k hk => ⟨mem_range.mp (mem_filter.mp hk).1,hc k hk⟩)
    have hu : (sites P).filter (fun k => c.testBit k) = C := by
      ext k
      rw [mem_filter,sites,mem_filter]
      exact ⟨fun he => mem_filter.mpr ⟨he.1.1,he.2⟩,fun he =>
        ⟨⟨(mem_filter.mp he).1,(hc k he).1⟩,(mem_filter.mp he).2⟩⟩
    simp only [mul_ite,mul_zero,← sum_filter,hu,← sum_mul,hw]
    change 3*A.card + b ≤ demand A.card + 2*C.card at hb
    omega

theorem pack_ok {rs : List Rule} (hr : ∀ r ∈ rs, r.Valid P) :
    (∑ k ∈ sites P, w k * stack P k rs) &&& required rs = required rs := by
  induction rs with
  | nil => simp [required]
  | cons r rs ih =>
    have ht : (∑ k ∈ sites P, w k * r.score P k) < 2^53 := by
      calc
        _ ≤ ∑ k ∈ sites P, w k * (2^51-1) :=
          sum_le_sum fun k _ => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (score_lt r P k))
        _ < _ := by rw [← sum_mul,hw]; decide
    have he : (∑ k ∈ sites P, w k * stack P k (r::rs)) =
        (∑ k ∈ sites P, w k * r.score P k) + 2^53 * ∑ k ∈ sites P, w k * stack P k rs := by
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [stack,mul_add,mul_left_comm (w k) (2^53)]
    rw [he,required]
    exact layer (score_ge h hs hl hw (hr r (List.mem_cons_self ..))) ht
      (ih (fun t ht => hr t (List.mem_cons_of_mem _ ht)))

end Chroma.Board.QuadMark
end

/- QuadPush -/
section
/-! Close a four-port shore by two edges or by an edge and a two-edge path.
The added path has a new vertex of degree two. This rules out all large
exceptions and yields a colour accepted by its two endpoints. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {A B G H : Frame V} {x y z : V}

theorem Cone.linked (h : A.Cone B x y z) (hl : A.Linked 2) : B.Linked 2 := by
  have one (T : Finset V) (ht : T ⊆ B.verts) (hn : T.Nonempty) (hz : z ∉ T) :
      2 ≤ B.cross T := by
    have ht' : T ⊆ A.verts := by
      rw [h.verts] at ht
      exact fun u hu => (mem_insert.mp (ht hu)).resolve_left fun e => hz (e ▸ hu)
    by_cases he : A.verts ⊆ T
    · have hs : B.verts \ T = {z} := by
        rw [h.verts, insert_sdiff_of_notMem _ hz, sdiff_eq_empty_iff_subset.mpr he]
        simp
      rw [← B.cross_compl ht, hs, B.cross_single]
      exact one_lt_card_iff.mpr ⟨x, y, (h.nb _ _).mpr (.inr (.inl ⟨rfl, .inl rfl⟩)),
        (h.nb _ _).mpr (.inr (.inl ⟨rfl, .inr rfl⟩)), h.ne⟩
    refine (hl T ⟨ht', he⟩ hn).trans (sum_le_sum fun u _ => card_le_card ?_)
    exact sdiff_subset_sdiff (fun v hv => (h.nb u v).mpr (.inl hv)) Subset.rfl
  intro T ht hn
  by_cases hz : z ∈ T
  · obtain ⟨u, hu, hu'⟩ := not_subset.mp ht.2
    rw [← B.cross_compl ht.1]
    exact one _ sdiff_subset ⟨u, mem_sdiff.mpr ⟨hu, hu'⟩⟩ (fun he => (mem_sdiff.mp he).2 hz)
  exact one _ ht.1 hn hz

theorem Cone.paint_of_linked (h : A.Cone B x y z) (hg : G.Least) (hl : A.Linked 2)
    (ha : 8 ≤ A.verts.card) (hs : A.verts.card + 1 < G.verts.card) : B.Paint := by
  by_contra hp
  have hv : B.verts.card = A.verts.card + 1 := by rw [h.verts, card_insert_of_notMem h.fresh]
  obtain ⟨f, hf, _⟩ := h.piece (hg.reduced (h.linked hl) (.inl (hv.trans_lt hs)) hp)
  have he : B.verts.card = 7 := Has.verts_card (show B.Has capSeven from ⟨f, hf⟩)
  omega

namespace PortCut
variable {S : Finset V} {a b : Fin 4 → V} {i j k l : Fin 4}

private theorem quad_first (h : G.PortCut S a b) (hij : i ≠ j)
    (hn : b j ∉ G.nb (b i)) :
    ∃ H, (G.restrict (G.verts \ S)).Adds H (b i) (b j) ∧
      ∀ r, r ≠ i → r ≠ j → (H.nb (b r)).card = 2 := by
  obtain ⟨H, he⟩ := Adds.exists_of_free (h.swap.shore.left i) (h.swap.shore.left j)
    (h.injB.ne hij) (fun e => hn (G.restrict_sub _ _ e))
    (h.swap.port_card i).le (h.swap.port_card j).le
  refine ⟨H, he, fun r hri hrj => ?_⟩
  rw [he.other (h.injB.ne hri) (h.injB.ne hrj), h.swap.port_card]

private theorem quad_extract (h : G.PortCut S a b) (hc : G.Cubic)
    (he : (G.restrict S).Adds H (a i) (a j))
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    {c : V → Hue} (hv : H.Valid c) {u v : Hue}
    (hk : H.Allow c (a k) u) (hl : H.Allow c (a l) v) :
    ∃ p, (G.restrict S).Realizes a c p ∧ p.PairEdge i j ∧ p.Accepts k u ∧ p.Accepts l v := by
  have hd := he.restriction hv
  have hm (x) (hx : x ∈ (G.restrict S).verts) (hn : ∀ r, x ≠ a r) :
      (G.restrict S).Local c x := by
    have h₃ := h.full_else hc x hx hn
    rw [Local, ite_eq_left h₃]
    exact hd.2 x hx h₃
  obtain ⟨p, hp⟩ := exists_realizes hd.1 hm h.port_card
  have ok (r t) (hr : (G.restrict S).Allow c (a r) t) : p.Accepts r t := by
    rw [← hp.test, Front, ite_eq_left (h.port_card r)]
    exact ⟨hr.1, hr.2 (h.port_card r)⟩
  rw [Allow, he.other (h.injA.ne hki) (h.injA.ne hkj)] at hk
  rw [Allow, he.other (h.injA.ne hli) (h.injA.ne hlj)] at hl
  refine ⟨p, hp, ⟨?_, ?_⟩, ok _ _ hk, ok _ _ hl⟩
  · rw [← hp.hue]
    exact ok _ _ (he.permit hv)
  · rw [← hp.hue]
    exact ok _ _ (he.symm.permit hv)

theorem quad_path (h : G.PortCut S a b) (hc : G.Crown)
    (hs : 6 ≤ S.card) (hy : 8 ≤ (G.verts \ S).card)
    (hl : (G.restrict (G.verts \ S)).Linked 2)
    (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hn : b j ∉ G.nb (b i)) :
    ∃ p, (G.restrict (G.verts \ S)).Offers b p ∧ p.PairEdge i j ∧ p.PairPath k l := by
  obtain ⟨H, he, hd⟩ := h.quad_first hij hn
  have hv : H.verts = G.verts \ S := he.verts.trans (G.restrict_verts h.swap.sub)
  have hb (r) : b r ∈ H.verts := by rw [hv]; exact h.right r
  have hz : a 0 ∉ H.verts := by rw [he.verts]; exact h.swap.shore.right 0
  obtain ⟨B, hB⟩ := Cone.exists_of_free (hb k) (hb l) (h.injB.ne hkl) hz
    (hd k hki hkj).le (hd l hli hlj).le
  have hp := hB.paint_of_linked hc.least (he.linked hl) (by rw [hv]; exact hy)
    (by rw [hv]; have := card_sdiff_add_card_eq_card h.sub; omega)
  by_contra he'
  refine hB.detect ?_ hp
  intro c hc' t hk hℓ
  obtain ⟨p, hr, hp', ht⟩ := h.swap.quad_extract hc.cubic he hki hkj hli hlj hc' hk hℓ
  exact he' ⟨p, ⟨c, hr⟩, hp', t, ht⟩

theorem quad_end10 (h : G.PortCut S a b) (hc : G.Crown)
    (hs : 6 ≤ S.card) (hy : 8 ≤ (G.verts \ S).card)
    (hl : (G.restrict (G.verts \ S)).Linked 2) (hn : b 1 ∉ G.nb (b 0)) :
    ∃ p, (G.restrict (G.verts \ S)).Offers b p ∧ p.end10 :=
  h.quad_path hc hs hy hl 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hn

theorem quad_end12 (h : G.PortCut S a b) (hc : G.Crown)
    (hs : 6 ≤ S.card) (hy : 8 ≤ (G.verts \ S).card)
    (hl : (G.restrict (G.verts \ S)).Linked 2) :
    ∃ p, (G.restrict (G.verts \ S)).Offers b p ∧ p.end12 := by
  by_cases hn : b 1 ∈ G.nb (b 0)
  · have hn' : b 2 ∉ G.nb (b 0) :=
      fun e => h.no_two_right hc hs hy (by decide : (1 : Fin 4) ≠ 2) ⟨hn, e⟩
    obtain ⟨p, hp, ht⟩ := h.quad_path hc hs hy hl 0 2 1 3 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hn'
    exact ⟨p, hp, .inr ht⟩
  obtain ⟨p, hp, ht⟩ := h.quad_end10 hc hs hy hl hn
  exact ⟨p, hp, .inl ht⟩

theorem quad_two_edges (h : G.PortCut S a b) (hc : G.Crown)
    (hl : (G.restrict (G.verts \ S)).Linked 2)
    (i j k l : Fin 4) (hij : i ≠ j) (hkl : k ≠ l)
    (hki : k ≠ i) (hkj : k ≠ j) (hli : l ≠ i) (hlj : l ≠ j)
    (hn : b j ∉ G.nb (b i)) (hn' : b l ∉ G.nb (b k)) :
    (∃ p, (G.restrict (G.verts \ S)).Offers b p ∧ p.PairEdge i j ∧ p.PairEdge k l) ∨
      ∃ H J, (G.restrict (G.verts \ S)).Adds H (b i) (b j) ∧
        H.Adds J (b k) (b l) ∧ J.Exceptional := by
  obtain ⟨H, he, hd⟩ := h.quad_first hij hn
  have hb (r) : b r ∈ H.verts := by rw [he.verts]; exact h.swap.shore.left r
  have hm : b l ∉ H.nb (b k) := by
    rw [he.other (h.injB.ne hki) (h.injB.ne hkj)]
    exact fun ht => hn' (G.restrict_sub _ _ ht)
  obtain ⟨J, hf⟩ := Adds.exists_of_free (hb k) (hb l) (h.injB.ne hkl) hm
    (hd k hki hkj).le (hd l hli hlj).le
  by_cases hp : J.Paint
  · obtain ⟨c, hv⟩ := hp
    obtain ⟨p, hr, hp', ht⟩ := h.swap.quad_extract hc.cubic he hki hkj hli hlj
      (hf.restriction hv) (hf.permit hv) (hf.symm.permit hv)
    refine .inl ⟨p, ⟨c, hr⟩, hp', ?_⟩
    rw [Border.PairEdge, ← hr.hue, ← hr.hue]
    exact ht
  have hs : J.verts.card < G.verts.card := by
    rw [hf.verts, he.verts, G.restrict_verts h.swap.sub]
    exact card_lt_card ⟨h.swap.sub, fun e => (mem_sdiff.mp (e (h.sub (h.left 0)))).2 (h.left 0)⟩
  exact .inr ⟨H, J, he, hf, hc.least.reduced (hf.linked (he.linked hl)) (.inl hs) hp⟩

theorem quad_edges (h : G.PortCut S a b) (hc : G.Crown)
    (hl : (G.restrict (G.verts \ S)).Linked 2) (hn : ∀ i j, b j ∉ G.nb (b i)) :
    (∃ p, (G.restrict (G.verts \ S)).Offers b p ∧ p.end68) ∨
      ∃ H J, (G.restrict (G.verts \ S)).Adds H (b 0) (b 1) ∧
        H.Adds J (b 2) (b 3) ∧ J.Exceptional :=
  h.quad_two_edges hc hl 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (hn 0 1) (hn 2 3)

end PortCut
end Chroma.Frame
end

/- QuadCheckMarks -/
section
/-! A schedule lists representatives for each lower port, a selection
of necessary inequalities and a list of references to the short charts. -/
namespace Chroma.Board.QuadMark

def core (j : ℕ) : Board := quadCores[j]?.getD (packed 0 0 0)

structure Schedule where
  ports : List ℕ
  tests : List Rule
  refs : List ℕ

def codes (P : Board) (s : Schedule) : List ℕ :=
  let units := s.ports.map fun k => (price P id k, stack P k s.tests)
  tally (required s.tests) 4 units (0,0)

def Schedule.Valid (s : Schedule) (j : ℕ) : Prop :=
  j < 99 ∧ (∀ k < 3*(core j).size, k < (core j).mate k → k ∈ s.ports) ∧
  (∀ r ∈ s.tests, r.Valid (core j)) ∧ lookup j (codes (core j) s) s.refs = true

instance (s : Schedule) (j : ℕ) : Decidable (s.Valid j) := by
  unfold Schedule.Valid
  infer_instance

open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}

theorem verified {j : ℕ} {s : Schedule} (he : s.Valid j)
    (hs : G.FourSide) (hl : G.Linked 2) (hj : G.joints.Nonempty)
    (ho : ∃ w, ({core j with span := w} : Board).Occurs R) :
    ∃ z ∈ quadMarks, (quadBoard z).Occurs R := by
  obtain ⟨w,⟨v,p,h⟩,hm⟩ := least_exists ho
  obtain ⟨hj',hp,hr,hh⟩ := he
  have hn : 3 ≤ G.verts.card := by
    obtain ⟨x,hx⟩ := hj
    exact (Frame.mem_joints.mp hx).symm.le.trans (card_le_card (G.nb_sub x))
  have hw : ∑ k ∈ sites (core j), w k = 4 := (h.holes_once hl hn hj).symm.trans hs.holes
  refine ⟨(j,cost (core j) w),lookup_mem hj' hh ?_,cost_occurs h hs hw hj⟩
  let u : ℕ → Weight := fun k => (price (core j) id k,stack (core j) k s.tests)
  apply tally_mem (f := u) hw _ _ _ (pack_ok h hs hm hw hr)
  · intro k hk _
    obtain ⟨hk,ho⟩ := mem_filter.mp hk
    exact List.mem_map.mpr ⟨k,hp _ (mem_range.mp hk) ho,rfl⟩
  · exact (prices h id).symm.trans (Nat.zero_add _).symm
  · exact (Nat.zero_add _).symm

theorem span_cases (hc : ∀ j < quadCores.length, ∃ s : Schedule, s.Valid j)
    (hs : G.FourSide) (hl : G.Linked 2) (hj : G.joints.Nonempty)
    (ho : ∃ P ∈ quadCores, ∃ w, ({P with span := w} : Board).Occurs R) :
    ∃ z ∈ quadMarks, (quadBoard z).Occurs R := by
  obtain ⟨P,hP,hw⟩ := ho
  obtain ⟨j,hj',rfl⟩ := List.mem_iff_getElem.mp hP
  obtain ⟨s,hs'⟩ := hc j hj'
  apply verified hs' hs hl hj
  rwa [core,List.getElem?_eq_getElem hj']

end Chroma.Board.QuadMark
end

/- QuadListLast -/
section
namespace Chroma.Board.QuadMark

def schedule16 : Schedule :=
  ⟨[0,1,2,5,7,8,10,11,14,16,17,20],
   [.cut 3 3 1,
   .move 427529602064427986709037874333914212 427529602064427986709037874333914212,
   .move 984818244535754528103549039457470465 984818244535754528103549039457470465,
   .move 856191128299779852005151242939631648 856191128299779852005151242939631648,
   .cut 252 1265024 2,
   .cut 248 1264640 1,
   .move 556156718300402662807435670853784707 556156718300402662807435670853784707,
   .cut 255 1264039 2,
   .cut 255 1263015 2],
   [441,442,717,330,719,151,447,307,684,689,523,593,596,497,606,499,1008,599,611,504,1010,537,764,903,774,917,792,1014,1029,814,822,436,
   550,965,938,874,1016,925,778,259,295,320,582,847,945,190,826,977,935,282,961,575,494,384,324,879,812,350,899,301,365,710,303,555,
   851,559,889,352,661,714]⟩

theorem audit16 : schedule16.Valid 16 := by decide +kernel

def schedule17 : Schedule :=
  ⟨[0,1,2,5,6,7,8,10,11,14,16,17],
   [.move 213034614657269661854155442056874643 774424233771677571416142296707143943,
   .cut 132 384 1,
   .cut 96 196608 1,
   .move 984796083494828262353962777782631984 984797311568823933859248982128737809,
   .move 774451712486347935001587381205767268 774451712486347935001587381205767268,
   .move 984817016461758856598262835111364640 984817016461758856598262835111364640,
   .move 984818244535754528103549039457470465 984818244535754528103549039457470465,
   .move 213028068909528713075401917616265479 213028068909528713075401917616265479],
   [524,536,551]⟩

theorem audit17 : schedule17.Valid 17 := by decide +kernel

def schedule19 : Schedule :=
  ⟨[0,1,2,4,5,7,8,10,11,13,14,17],
   [.move 172795618836108459724604837622849735 856178123536371414977088262355197128,
   .cut 180 156032 2,
   .move 856191128096484107932869690022830279 856191128096484107932869690022830279,
   .move 901820091252900499953137604256476489 901820091252900499953137604256476489,
   .cut 75 2101 2,
   .move 517184475491783309928921473431514441 517184475491783309928921473431514441,
   .move 984797388959912687230070589105963042 984797388959912687230070589105963042,
   .move 901800502089718848023680375707018571 901800502089718848023680375707018571],
   [158,167,507,664,177,473,625,471,665,930,648,896,360,670,678,739,155,481,635,823,506,692,681,683,1026,530,531]⟩

theorem audit19 : schedule19.Valid 19 := by decide +kernel

def schedule20 : Schedule :=
  ⟨[0,1,2,4,5,7,8,10,11,13,14,20],
   [.move 213029499651323302992873577296101441 341661730975565963370769335030809602,
   .move 901799032737212509401594456796582483 901799032737212509401594456796582483,
   .move 341661807807826433484328445604365376 341661807807826433484328445604365376,
   .move 984818205882542588421499036739241985 984818205882542588421499036739241985,
   .cut 199 1048871 1,
   .cut 253 1076614 1,
   .move 258642634662496354464423865661705874 258642634662496354464423865661705874,
   .cut 254 1076656 1,
   .cut 255 1076661 2,
   .move 341661730975565963370769335030809602 213029499651323302992873577296101441,
   .cut 255 1075639 2,
   .move 901799071390424449083644459515826802 901799071390424449083644459515826802,
   .move 130010288289468028839070130783373940 130010288289468028839070130783373940,
   .cut 255 1076662 2,
   .cut 255 1076647 2,
   .move 213029461434798107858974710726033442 213029461434798107858974710726033442],
   [238,237,279,210,216,414,265,253,236,377,511,170,411,390,233,545,565,579,405,749,587,773,769,408,911,591,846,864,782,802,465,986,
   659,1021,882,857,636,675,212,183,650,546,569,838,765,553,400,544,175,673,667,657,505,169,513,666,682,312,340,797,245,583,249,287,
   542,420,470,462,165,286,318,326,345,235,693,476,168,656,996,166,919,948,662,257,479,275,207,643,850,886,983,222,747,830,202,975,
   364,963,623,730,285,1020,762,193,187,146,375,953,951,566,385,145,517,902]⟩

theorem audit20 : schedule20.Valid 20 := by decide +kernel

def schedule21 : Schedule :=
  ⟨[0,1,2,4,5,6,7,8,11,13,14,17],
   [.move 558671813767410809339780871224791141 341652690022396903223378097781909865,
   .move 944574018494034720927708453032724481 944574018494034720927708453032724481,
   .move 41645594769426206338170622518253302 41645594769426206338170622518253302,
   .move 813433313844597218422817192635713039 813433313844597218422817192635713039,
   .move 598906922658980672460462273377341603 598906922658980672460462273377341603,
   .move 644536949763852731307946908095795795 644536949763852731307946908095795795,
   .cut 255 158135 2,
   .move 469026183954841010915482807844739335 469026183954841010915482807844739335,
   .cut 253 158150 1,
   .cut 255 158197 2,
   .cut 254 158192 1,
   .move 1401368727706399162330036092491479 1401368727706399162330036092491479,
   .cut 247 156085 1,
   .cut 255 158198 2,
   .cut 255 158071 2],
   [703,406,217,276,214,543,733,732,371,407,239,211,744,586,884,768,590,412,770,870,869,624,581,753,477,1000,1004,638,1024,995,572,327,
   863,821,328,427,374,163,209,454,401,252,160,248,251,148,254,992,865,232,568,973,964,455,208,920,644,645,956,519,700,291,754,861,
   912,422,724,534,518,394,541,731,266,696,653,845,860,713,558,528,344,573,451,277,428,915,292,630,697,153,393,485,154]⟩

theorem audit21 : schedule21.Valid 21 := by decide +kernel

def schedule22 : Schedule :=
  ⟨[0,1,2,4,5,7,8,10,11,12,13,14],
   [.move 903058011887022905427535200584704199 942056466241399870997898554199652749,
   .move 598909378408933188914459118371423728 598909378408933188914459118371423728,
   .move 340397674993829367202762197185150512 558673003224501345560300209580525071,
   .move 773192974857297761144379698303251916 773192974857297761144379698303251916,
   .move 983556809752260507758373414940844262 983556809752260507758373414940844262,
   .move 856191128336087917518276795829421120 856191128336087917518276795829421120,
   .move 469027488626188933723629094409847343 469027488626188933723629094409847343,
   .cut 253 32134 1,
   .move 901820091056964371729651941932317100 901820091056964371729651941932317100,
   .move 301409730593111061726749702848778403 301409730593111061726749702848778403,
   .cut 255 32182 2,
   .cut 255 32151 2,
   .move 942056466241399870997898554199652749 903058011887022905427535200584704199,
   .move 597644018237371587565872353347228243 597644018237371587565872353347228243,
   .move 41636477102624998416250639929857782 41636477102624998416250639929857782],
   [402,230,247,161,176,459,149,859,562,842,654,626,701,270,752,651,913,588,628,290,423,646,267,342,726,571,971,557,526,712,1002,723,
   533,521,695,392,484,152]⟩

theorem audit22 : schedule22.Valid 22 := by decide +kernel

def schedule23 : Schedule :=
  ⟨[0,1,2,4,5,6,7,8,11,14,16,17],
   [.cut 96 196608 1,
   .cut 129 6 1,
   .move 983559507066332453031978105531630656 983559507066332453031978105531630656,
   .move 2657688426459095441442169056156343 2657688426459095441442169056156343,
   .move 645820670540391363236678876600423026 774425539279253659521907414402450959,
   .move 984817016461758856598262835111364640 984817016461758856598262835111364640,
   .move 774425539279253659521907414402450959 645820670540391363236678876600423026,
   .cut 159 503 2,
   .move 984814319147683291297612996380035104 984814319147683291297612996380035104,
   .move 2662841888526003752664416481729207 2662841888526003752664416481729207,
   .cut 126 215280 2],
   [794,875,641,1013,1012,539,679,522,725,674,336,610,492]⟩

theorem audit23 : schedule23.Valid 23 := by decide +kernel

end Chroma.Board.QuadMark
end

/- QuadListFirst -/
section
namespace Chroma.Board.QuadMark

def schedule8 : Schedule :=
  ⟨[0,1,2,5,7,8,11,13,14,17,19,20],
   [.cut 3 3 1,
   .cut 192 1572864 1,
   .move 944576715845590642885204992974784513 944576715845590642885204992974784513,
   .move 856191128217466871080814986292925540 856191128217466871080814986292925540,
   .cut 15 167 2,
   .cut 240 1728512 2,
   .move 984818244535754528103549039457470465 984818244535754528103549039457470465,
   .move 170251816700215242420998814591306387 170251816700215242420998814591306387],
   [707,431,150,705,738,1007,535,888,640,642,704]⟩

theorem audit8 : schedule8.Valid 8 := by decide +kernel

def schedule9 : Schedule :=
  ⟨[0,1,2,5,7,8,11,13,14,17,19,20],
   [.cut 3 3 1,
   .cut 48 24576 1,
   .cut 192 1572864 1,
   .cut 15 167 2,
   .move 944576715845590642885204992975800352 944576715845590642885204992975800352,
   .move 984818244534582237517664797453289504 984818244534582237517664797453289504,
   .move 984818244535754528103549039457470465 984818244535754528103549039457470465,
   .move 684792990826286621198449504368465027 684792990826286621198449504368465027],
   [720,500,887,514]⟩

theorem audit9 : schedule9.Valid 9 := by decide +kernel

def schedule10 : Schedule :=
  ⟨[0,1,2,5,7,8,10,11,14,16,17,20],
   [.cut 3 3 1,
   .cut 20 384 1,
   .cut 232 1248256 2,
   .move 984818244535754492362981331494340640 984818244535754492362981331494340640,
   .move 984818244535754528103549039457470465 984818244535754528103549039457470465,
   .move 687314632634990140659775975698040864 687314632634990140659775975698040864,
   .move 901810847912836056610877765477341447 901810847912836056610877765477341447],
   [323,668,677,893,602,529]⟩

theorem audit10 : schedule10.Valid 10 := by decide +kernel

def schedule11 : Schedule :=
  ⟨[0,1,2,5,7,8,11,13,14,17,19,20],
   [.cut 3 3 1,
   .cut 12 384 1,
   .cut 240 1728512 2,
   .move 815949599407495025517472791611315331 815949599407495025517472791611315331,
   .move 644551462136122735868524468073961735 684792990825114330500984272551450887,
   .move 984818244535754528102457258771843104 984818244535754528102457258771843104,
   .move 984818244535754528103549039457470465 984818244535754528103549039457470465],
   [491]⟩

theorem audit11 : schedule11.Valid 11 := by decide +kernel

def schedule12 : Schedule :=
  ⟨[0,1,2,5,7,8,10,11,14,16,17,20],
   [.cut 3 3 1,
   .cut 232 1248256 2,
   .move 687314632634990140659775975697025025 687314632634990140659775975697025025,
   .cut 23 295 2,
   .move 901810847912838568826849989293544548 901810847912838568826849989293544548,
   .move 984818244535754528103549039457470465 984818244535754528103549039457470465,
   .move 645805046059974352182721329652307075 645805046059974352182721329652307075],
   [171,174,1019,448,736,532,416,487,490,601,501,680,434,631,943,967,900,1015,439,652,968,386,672,676,898,515,686]⟩

theorem audit12 : schedule12.Valid 12 := by decide +kernel

def schedule13 : Schedule :=
  ⟨[0,1,2,5,7,8,10,11,14,17,19,20],
   [.cut 3 3 1,
   .cut 192 1572864 1,
   .move 944576715845590642885204992974784513 944576715845590642885204992974784513,
   .move 984818244535754528103549039457470465 984818244535754528103549039457470465,
   .move 41624700381931241200786225844836086 41624700381931241200786225844836086,
   .cut 252 1723776 2],
   [383,335,382,309,429,430,164,617,616,614,605,658,737,415,502,806,793,876,816,980,639,815,872,918,811,634,325,959,891,621,722,516,
   144]⟩

theorem audit13 : schedule13.Valid 13 := by decide +kernel

def schedule14 : Schedule :=
  ⟨[0,1,2,5,7,8,10,11,14,16,17,20],
   [.cut 3 3 1,
   .move 687314632634982828865412750217614436 687314632634982828865412750217614436,
   .move 984818244535754528103549039457470465 984818244535754528103549039457470465,
   .cut 252 1265024 2,
   .cut 248 1264640 1,
   .cut 255 1263015 2,
   .cut 255 1199527 2,
   .cut 255 1133991 2],
   [1017,440,332,334,367,331,716,445,443,306,687,449,727,308,172,446,1018,688,486,592,608,609,613,607,496,597,594,604,178,600,706,603,
   417,598,489,1009,904,907,788,790,805,787,775,905,908,810,435,926,819,878,433,924,942,432,923,871,809,791,873,940,966,779,927,777,
   438,941,296,297,370,348,885,841,997,862,868,663,978,619,283,803,818,612,357,954,972,387,315,369,322,298,300,354,1003,892,894,359,
   493,799,957,1005,574,280,921,855,281,355,852,960,366,817,305,381,998,302,880,578,729,379,351,856,200,196,195,549]⟩

theorem audit14 : schedule14.Valid 14 := by decide +kernel

def schedule15 : Schedule :=
  ⟨[0,1,2,5,7,8,9,10,11,14,17,20],
   [.cut 3 3 1,
   .move 470296775301454236929971252273124452 815942976390807004849955294674981988,
   .move 856191128097658910735816838092985444 856191128097658910735816838092985444,
   .move 984818244535754528103549039457470465 984818244535754528103549039457470465,
   .cut 236 1183104 1,
   .move 944566167321038048388405434811254816 944566167321038048388405434811254816,
   .cut 252 1200000 2,
   .move 687302856111395275473796156866267168 687302856111395275473796156866267168,
   .cut 255 1199015 2],
   [718,444,690,333,173,525,498,595,1011,615,488,538,776,939,437,877,632,552,906,789,633,321,576,669,1006,637,495,671,299,284,840,801,
   970,358,304,560,368,715]⟩

theorem audit15 : schedule15.Valid 15 := by decide +kernel

end Chroma.Board.QuadMark
end

/- QuadDelete -/
section
/-! A non-triangular edge is an admissible two-vertex complement.
A three-point complement containing this edge cannot have boundary three. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y : V} {S : Finset V}

theorem Crown.exists_edge_no_triangle (h : G.Crown) (hn : 8 ≤ G.verts.card) :
    ∃ x y, y ∈ G.nb x ∧ Disjoint (G.nb x) (G.nb y) := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < G.verts.card by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (G.nb x).card by rw [h.cubic _ hx]; decide)
  by_cases he : Disjoint (G.nb x) (G.nb y)
  · exact ⟨x, y, hy, he⟩
  rw [disjoint_left] at he
  push Not at he
  obtain ⟨z, hz, hzy⟩ := he
  obtain ⟨u, v, w, e⟩ := h.linked.triangle_legs h.cubic hn hy hz hzy
  have hm : u ∉ ({y,z} : Finset V) := fun a => e.outI (mem_insert_of_mem a)
  have ht : G.nb x = {u,y,z} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset e.hiI (insert_subset hy
      (singleton_subset_iff.mpr hz))) ?_
    rw [card_insert_of_notMem hm, card_pair (G.ne hzy)]
    exact G.bound x
  refine ⟨x, u, e.hiI, disjoint_left.mpr ?_⟩
  intro a ha ha'
  rw [ht, mem_insert, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · exact G.loop _ ha'
  · exact e.hjI (G.symm ha')
  · exact e.hkI (G.symm ha')

theorem nb_inter_pair_le_one (hd : Disjoint (G.nb x) (G.nb y)) (z : V) :
    (G.nb z ∩ {x,y}).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  simp only [mem_inter, mem_insert, mem_singleton] at ha hb
  rcases ha with ⟨ha, rfl | rfl⟩ <;> rcases hb with ⟨hb, rfl | rfl⟩
  · rfl
  · exact (disjoint_left.mp hd (G.symm ha) (G.symm hb)).elim
  · exact (disjoint_left.mp hd (G.symm hb) (G.symm ha)).elim
  · rfl

theorem Cubic.small_with_edge (hc : G.Cubic) (he : y ∈ G.nb x)
    (hd : Disjoint (G.nb x) (G.nb y)) (hs : S ⊆ G.verts) (hm : {x,y} ⊆ S)
    (hn : S.card ≤ 3) : 4 ≤ G.cross S := by
  have ht := card_sdiff_add_card_eq_card hm
  rw [card_pair (G.ne he)] at ht
  by_cases h0 : (S \ {x,y}).card = 0
  · have hp := eq_of_subset_of_card_le hm (by rw [card_pair (G.ne he)]; omega)
    rw [← hp, hc.cross_pair he]
  obtain ⟨z, hz⟩ := card_eq_one.mp (show (S \ {x,y}).card = 1 by omega)
  obtain ⟨hzs, hze⟩ := mem_sdiff.mp (show z ∈ S \ {x,y} by rw [hz]; simp)
  have h := G.cross_insert_balance (hm.trans hs) (hs hzs) hze
  have eq := (union_sdiff_of_subset hm).symm
  rw [hz, union_singleton] at eq
  rw [← eq, hc.cross_pair he, hc _ (hs hzs)] at h
  have := nb_inter_pair_le_one hd z
  omega

theorem Crown.four_side_of_edge (h : G.Crown) (he : y ∈ G.nb x)
    (hd : Disjoint (G.nb x) (G.nb y)) :
    (G.restrict (G.verts \ {x,y})).FourSide := by
  have hp : {x,y} ⊆ G.verts :=
    insert_subset (G.src he) (singleton_subset_iff.mpr (G.sub he))
  have hs : G.verts \ {x,y} ⊆ G.verts := sdiff_subset
  have hc := (G.cross_compl hp).trans (h.cubic.cross_pair he)
  refine ⟨h.linked.restrict_small_cross hs (by omega), ?_, ?_, ?_⟩
  · intro z hz
    rw [G.restrict_verts hs] at hz
    rw [G.restrict_nb hz]
    have hb : G.nb z \ (G.verts \ {x,y}) ⊆ G.nb z ∩ {x,y} := by
      intro t ht
      obtain ⟨ht, ht'⟩ := mem_sdiff.mp ht
      exact mem_inter.mpr ⟨ht, by_contra fun hm => ht' (mem_sdiff.mpr ⟨G.sub ht, hm⟩)⟩
    have := (card_le_card hb).trans (nb_inter_pair_le_one hd z)
    have := card_sdiff_add_card_inter (G.nb z) (G.verts \ {x,y})
    have := h.cubic z (hs hz)
    omega
  · rw [G.holes_restrict hs, h.cubic.boundary hs, hc]
  · intro T ht hn
    rw [G.restrict_verts hs] at ht
    have hu := ht.trans hs
    rw [G.boundary_restrict ht, h.cubic.boundary hu]
    by_cases hb : 4 ≤ (G.verts \ T).card
    · exact h.three _ hu hn hb
    have hm : {x,y} ⊆ G.verts \ T := fun _ ha =>
      mem_sdiff.mpr ⟨hp ha, fun e => (mem_sdiff.mp (ht e)).2 ha⟩
    rw [← G.cross_compl hu]
    exact h.cubic.small_with_edge he hd sdiff_subset hm (by omega)

theorem Crown.delete_edge (h : G.Crown) (hn : 8 ≤ G.verts.card) :
    ∃ x y, y ∈ G.nb x ∧ Disjoint (G.nb x) (G.nb y) ∧
      (G.restrict (G.verts \ {x,y})).FourSide ∧
      (G.restrict (G.verts \ {x,y})).verts.card + 2 = G.verts.card := by
  obtain ⟨x, y, he, hd⟩ := h.exists_edge_no_triangle hn
  refine ⟨x, y, he, hd, h.four_side_of_edge he hd, ?_⟩
  have hp := insert_subset (G.src he) (singleton_subset_iff.mpr (G.sub he))
  rw [G.restrict_verts sdiff_subset, ← card_pair (G.ne he)]
  exact card_sdiff_add_card_eq_card hp

end Chroma.Frame
end

/- QuadBridge -/
section
/-! A bridge in a four-edge shore cuts off two triangles.  The minimum
degree condition rules out the point ends that can occur for a general
four-hole restriction. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {H : Frame V} {S : Finset V} {x y : V}

theorem FourSide.bridge_end (h : H.FourSide) (e : H.Bridge S x y) :
    S.card = 3 ∧ ∃ u v, S = {x,u,v} ∧ H.nb x = {y,u,v} ∧
      H.nb u = {x,v} ∧ H.nb v = {x,u} := by
  have hl : (H.restrict S).Linked 2 := (e.block_of_four h.p3 h.holes.le).2.2.1
  have hv := H.restrict_verts e.sub
  have hx : x ∈ (H.restrict S).verts := hv.symm ▸ e.src
  have htwo : 2 ≤ (H.restrict S).verts.card := by
    have ht := card_lt_card (show (H.restrict S).nb x ⊂ (H.restrict S).verts from
      ⟨(H.restrict S).nb_sub x, fun p => (H.restrict S).loop _ (p hx)⟩)
    have := e.nb_card
    have := h.degree _ (e.sub e.src)
    omega
  have hn : S.card = 3 := by
    have ht := hl.three_of_two htwo
    rw [hv] at ht
    by_contra! he
    have := (e.boundary_of_four h.p3 h.holes.le).2.1
    have := h.bound S e.sub (by omega)
    omega
  have full (w : V) (hw : w ∈ S) : (H.restrict S).nb w = S.erase w := by
    refine eq_of_subset_of_card_le (fun _ hm =>
      mem_erase.mpr ⟨((H.restrict S).ne hm).symm, (H.restrict_mem.mp hm).2.2⟩) ?_
    rw [card_erase_of_mem hw, hn]
    exact hl.degree htwo (hv.symm ▸ hw)
  obtain ⟨u, v, huv, hp⟩ := card_eq_two.mp
    (show (S.erase x).card = 2 by rw [card_erase_of_mem e.src, hn])
  have hu := mem_erase.mp (show u ∈ S.erase x by rw [hp]; simp)
  have hw := mem_erase.mp (show v ∈ S.erase x by rw [hp]; simp)
  have he := (insert_erase e.src).symm.trans (congrArg (insert x) hp)
  refine ⟨hn, u, v, he, ?_, ?_, ?_⟩
  · rw [e.nb_eq, full x e.src, hp]
  · rw [e.nb_else hu.2 hu.1, full u hu.2, he, insert_comm x u, erase_insert]
    simp [hu.1, huv]
  · rw [e.nb_else hw.2 hw.1, full v hw.2, he, pair_comm u v, insert_comm x v, erase_insert]
    simp [hw.1, huv.symm]

theorem FourSide.has_tt (h : H.FourSide) (hb : ¬ H.Linked 2) : H.Has House.tt := by
  obtain ⟨S, x, y, e⟩ := h.linked.exists_bridge hb
  obtain ⟨hn, u, v, ha, hx, hu, hv⟩ := h.bridge_end e
  obtain ⟨hm, w, z, hd, hy, hw, hz⟩ := h.bridge_end e.swap
  have he := (union_sdiff_of_subset e.sub).symm
  rw [hd, ha, insert_union, insert_union, singleton_union] at he
  have hc := card_sdiff_add_card_eq_card e.sub
  rw [hm, hn] at hc
  let f := fun i : ℕ => ([x,u,v,y,w,z][i]?).getD x
  have eq : H.verts = (range House.tt.length).image f := by
    rw [show range House.tt.length = {0,1,2,3,4,5} by decide]
    simp only [image_insert, image_singleton]
    exact he
  refine ⟨f, eq, card_image_iff.mp (by rw [← eq, ← hc, card_range]; rfl), ?_⟩
  intro i hi
  change i < 6 at hi
  interval_cases i
  · rw [show typed House.tt 0 = {3,1,2} by decide, image_insert, image_insert, image_singleton]
    exact hx
  · rw [show typed House.tt 1 = {0,2} by decide, image_insert, image_singleton]
    exact hu
  · rw [show typed House.tt 2 = {0,1} by decide, image_insert, image_singleton]
    exact hv
  · rw [show typed House.tt 3 = {0,4,5} by decide, image_insert, image_insert, image_singleton]
    exact hy
  · rw [show typed House.tt 4 = {3,5} by decide, image_insert, image_singleton]
    exact hw
  · rw [show typed House.tt 5 = {3,4} by decide, image_insert, image_singleton]
    exact hz

end Chroma.Frame
end

/- QuadOrderPair -/
section
/-! Arbitrary numbering of the four vertices left deficient by deleting
the ends of an edge can be permuted to record both neighbourhoods. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {x y z : V}

theorem Cubic.neighbor_of_defect (hc : G.Cubic) {S : Finset V} (hz : z ∈ G.verts \ S)
    (hd : ((G.restrict (G.verts \ S)).nb z).card = 2) : (G.nb z ∩ S).Nonempty := by
  by_contra hn
  have hb : G.nb z ⊆ G.verts \ S := fun u hu =>
    mem_sdiff.mpr ⟨G.sub hu, fun hs => hn ⟨u, mem_inter.mpr ⟨hu, hs⟩⟩⟩
  rw [G.restrict_nb hz, inter_eq_left.mpr hb, hc _ (mem_sdiff.mp hz).1] at hd
  contradiction

theorem Cubic.order_pair_ports (hc : G.Cubic) (he : y ∈ G.nb x)
    {t : Fin 4 → V} (hi : Function.Injective t) (hm : ∀ i, t i ∈ G.verts \ {x,y})
    (hd : ∀ i, ((G.restrict (G.verts \ {x,y})).nb (t i)).card = 2) :
    ∃ σ : Equiv.Perm (Fin 4), G.nb x = {y,t (σ 0),t (σ 1)} ∧
      G.nb y = {x,t (σ 2),t (σ 3)} := by
  obtain ⟨u, v, _, hx⟩ := card_eq_two.mp
    (show ((G.nb x).erase y).card = 2 by rw [card_erase_of_mem he, hc _ (G.src he)])
  obtain ⟨w, z, _, hy⟩ := card_eq_two.mp
    (show ((G.nb y).erase x).card = 2 by rw [card_erase_of_mem (G.symm he), hc _ (G.sub he)])
  let a : Fin 4 → V := ![u,v,w,z]
  have hp (i) : ∃ j, t i = a j := by
    obtain ⟨r, hr0⟩ := hc.neighbor_of_defect (hm i) (hd i)
    obtain ⟨hr, hr'⟩ := mem_inter.mp hr0
    have ho := (mem_sdiff.mp (hm i)).2
    rw [mem_insert, mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · have h : t i ∈ (G.nb r).erase y :=
        mem_erase.mpr ⟨fun e => ho (mem_insert_of_mem (mem_singleton.mpr e)), G.symm hr⟩
      rw [hx, mem_insert, mem_singleton] at h
      exact h.elim (fun e => ⟨0,e⟩) (fun e => ⟨1,e⟩)
    · have h : t i ∈ (G.nb r).erase x :=
        mem_erase.mpr ⟨fun e => ho (mem_insert.mpr (.inl e)), G.symm hr⟩
      rw [hy, mem_insert, mem_singleton] at h
      exact h.elim (fun e => ⟨2,e⟩) (fun e => ⟨3,e⟩)
  choose f hf using hp
  have hfi : Function.Injective f := fun i j e => hi
    ((hf i).trans ((congrArg a e).trans (hf j).symm))
  let τ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi)
  have ht (i) : t (τ.symm i) = a i := by
    have h : t (τ.symm i) = a (τ (τ.symm i)) := hf _
    rwa [Equiv.apply_symm_apply] at h
  refine ⟨τ.symm, ?_, ?_⟩
  · rw [ht, ht]
    exact (insert_erase he).symm.trans (congrArg (insert y) hx)
  · rw [ht, ht]
    exact (insert_erase (G.symm he)).symm.trans (congrArg (insert x) hy)

end Chroma.Frame
end

/- QuadSmall -/
section
/-! The finite inputs for the small opposite shores. The catalogue lists
the primary four-port shore, while closures record its interactions with
each of the four possible kinds of complement. -/
namespace Chroma.QuadSheet
open Finset

def Catalogue (V : Type) [DecidableEq V] : Prop :=
  ∀ H : Frame V, H.FourSide → 6 ≤ H.verts.card → H.verts.card ≤ 12 →
    ∃ n ∈ [6,8,10,12], ∃ t ∈ sheets n, H.Has (table n t)

structure Closures (V : Type) [DecidableEq V] : Prop where
  pp : ∀ {H : Frame V} {f : ℕ → V} {n x : ℕ} {xs : List ℕ},
    xs ∈ blocks n → x ∈ xs → H.Models (table n (number n x)) f →
    ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 2 < σ 3 →
      (∃ p, H.Offers (f ∘ ports n x) p ∧ ∃ c, Attached House.pp pairTips (p.reindex σ) c) ∨
      (∀ G : Frame V, G.Has (pairWhole (table n (number n x)) (ports n x ∘ σ)) → G.Exceptional)
  sq : ∀ {H : Frame V} {f : ℕ → V} {n x : ℕ} {xs : List ℕ},
    xs ∈ blocks n → x ∈ xs → H.Models (table n (number n x)) f →
    ∀ σ : Equiv.Perm (Fin 4), n = 12 →
      ∃ p, H.Offers (f ∘ ports n x) p ∧ ∃ c, Attached House.square squareTips (p.reindex σ) c
  pt : ∀ {H : Frame V} {f : ℕ → V} {n x : ℕ} {xs : List ℕ},
    xs ∈ blocks n → x ∈ xs → H.Models (table n (number n x)) f →
    ∀ σ : Equiv.Perm (Fin 4), n = 12 →
      ∃ p, H.Offers (f ∘ ports n x) p ∧ ∃ c, Attached House.pt ptTips (p.reindex σ) c
  six : ∀ {H : Frame V} {f : ℕ → V} {n x : ℕ} {xs ys : List ℕ} {y : ℕ},
    xs ∈ blocks n → x ∈ xs → H.Models (table n (number n x)) f →
    ∀ σ : Equiv.Perm (Fin 4), n = 10 ∨ n = 12 → ys ∈ blocks 6 → y ∈ ys →
      ∃ p, H.Offers (f ∘ ports n x) p ∧ ∃ c, Attached (table 6 (number 6 y))
        (ports 6 y) (p.reindex σ) c

variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V}
  {n k : ℕ} {a b : Fin 4 → ℕ} {f g : ℕ → V} {t : Table}

theorem Catalogue.pick (book : Catalogue V) (hh : H.FourSide) (hn : H.verts.card = n)
    (ha : 6 ≤ n) (hb : n ≤ 12) :
    ∃ xs ∈ blocks n, ∃ x ∈ xs, H.Has (table n (number n x)) := by
  obtain ⟨m,_,k,hk,hm⟩ := book H hh (by omega) (by omega)
  have eq := hm.verts_card
  rw [length,hn] at eq
  subst m
  obtain ⟨xs,hxs,hk⟩ := List.mem_flatMap.mp hk
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
  exact ⟨xs,hxs,x,hx,hm⟩

theorem Ready.in_range (r : Ready n k a) (i : Fin 4) : a i < (table n k).length := by
  rw [length]
  exact r.bound i

theorem Ready.tip_count (r : Ready n k a) (j : ℕ) (hj : j < (table n k).length) :
    (univ.filter fun i => a i = j).card + (typed (table n k) j).card = 3 := by
  by_cases h : ∃ i, j = a i
  · obtain ⟨i,rfl⟩ := h
    have he : (univ.filter fun k => a k = a i) = {i} := by
      ext z
      simp [r.inj.eq_iff]
    rw [he,card_singleton,r.two]
  rw [r.three j (by rwa [length] at hj) (not_exists.mp h)]
  have he : (univ.filter fun i => a i = j) = ∅ := by
    ext i
    simp [Ne.symm (not_exists.mp h i)]
  rw [he,card_empty]

theorem Ready.seam (r : Ready n k a) (m : (G.restrict S).Models (table n k) f)
    (m' : (G.restrict (G.verts \ S)).Models t g) (hb : ∀ i, b i < t.length)
    {σ : Equiv.Perm (Fin 4)} (he : ∀ i, (g ∘ b) i ∈ G.nb ((f ∘ a) (σ i))) :
    G.Shore (G.restrict S) ((f ∘ a) ∘ σ) (g ∘ b) := by
  refine r.shore m σ (fun i => ?_) he
  have hv : g (b i) ∈ (G.restrict (G.verts \ S)).verts :=
    m'.copy.verts (mem_image_of_mem g (mem_range.mpr (hb i)))
  exact (mem_sdiff.mp (mem_inter.mp hv).2).2

theorem Ready.attach (r : Ready n k a) (m : (G.restrict S).Models (table n k) f)
    (m' : (G.restrict (G.verts \ S)).Models t g) (hw : WellFormed t)
    (hb : ∀ i, b i < t.length) {σ : Equiv.Perm (Fin 4)}
    (he : ∀ i, (g ∘ b) i ∈ G.nb ((f ∘ a) (σ i)))
    (hc : ∃ p, (G.restrict S).Offers (f ∘ a) p ∧ ∃ c, Attached t b (p.reindex σ) c) :
    G.Paint := by
  obtain ⟨p,hp,c,hc⟩ := hc
  exact (r.seam m m' hb he).paint_of_attached m' hw hb (hp.reindex σ) hc

end Chroma.QuadSheet
end

/- QuadRightOrder -/
section
/-! On the far shore an attachment vertex may be repeated.  Match the
occurrences of each table label with its actual neighbours across the cut. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
  {n : ℕ} {a : Fin n → V} {s : Table} {g : ℕ → V} {b : Fin n → ℕ}

theorem Cubic.cut_one_tip (hc : G.Cubic) (hs : S ⊆ G.verts) {x : V}
    (hx : x ∈ S) (hd : ((G.restrict S).nb x).card = 2) :
    (G.nb x \ S).card = 1 := by
  rw [G.restrict_nb hx] at hd
  have := card_sdiff_add_card_inter (G.nb x) S
  have := hc x (hs hx)
  omega

theorem Cubic.cut_tips_of_order (hc : G.Cubic) (hs : S ⊆ G.verts) (he : G.cross S = n)
    (hi : Function.Injective a) (hm : ∀ i, a i ∈ S)
    (hd : ∀ i, ((G.restrict S).nb (a i)).card = 2) :
    G.cutTips S = univ.image a := by
  have ho (i) := hc.cut_one_tip hs (hm i) (hd i)
  symm
  refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ =>
    G.mem_cutTips.mpr ⟨hm i, card_pos.mp (by rw [ho]; decide)⟩) ?_
  rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin, ← he]
  calc
    _ = ∑ _ ∈ G.cutTips S, 1 := by simp
    _ ≤ G.cross S := by
      rw [cutTips, sum_filter]
      refine sum_le_sum fun x _ => ?_
      split <;> omega

private theorem table_exit_card (hc : G.Cubic)
    (m : (G.restrict (G.verts \ S)).Models s g) (hw : WellFormed s)
    (j : ℕ) (hj : j < s.length) :
    (G.nb (g j) ∩ S).card + (typed s j).card = 3 := by
  have hv : g j ∈ G.verts \ S :=
    (mem_inter.mp (m.copy.verts (mem_image_of_mem g (mem_range.mpr hj)))).2
  have ht : G.nb (g j) \ (G.verts \ S) = G.nb (g j) ∩ S := by
    ext x
    rw [mem_sdiff, mem_sdiff, mem_inter]
    exact ⟨fun e => ⟨e.1, by_contra fun hm => e.2 ⟨G.sub e.1, hm⟩⟩,
      fun e => ⟨e.1, fun h => h.2 e.2⟩⟩
  have h := card_sdiff_add_card_inter (G.nb (g j)) (G.verts \ S)
  rw [ht, ← G.restrict_nb hv, m.nb j hj, m.copy.card hj hw, hc _ (mem_sdiff.mp hv).1] at h
  exact h

theorem Cubic.order_model_tips (hc : G.Cubic) (hs : S ⊆ G.verts) (he : G.cross S = n)
    (hi : Function.Injective a) (hm : ∀ i, a i ∈ S)
    (hd : ∀ i, ((G.restrict S).nb (a i)).card = 2)
    (m : (G.restrict (G.verts \ S)).Models s g) (hw : WellFormed s)
    (hb : ∀ i, b i < s.length)
    (ht : ∀ j < s.length, (univ.filter fun i => b i = j).card + (typed s j).card = 3) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, (g ∘ b) i ∈ G.nb (a (σ i)) := by
  let I (j : ℕ) := univ.filter fun i => b i = j
  let J (j : ℕ) := univ.filter fun i => g j ∈ G.nb (a i)
  have out (j) (hj : j < s.length) : g j ∉ S :=
    (mem_sdiff.mp (mem_inter.mp (m.copy.verts (mem_image_of_mem g (mem_range.mpr hj)))).2).2
  have size (j) (hj : j < s.length) : (I j).card = (J j).card := by
    have img : (J j).image a = G.nb (g j) ∩ S := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, h, rfl⟩ := mem_image.mp hx
        exact mem_inter.mpr ⟨G.symm (mem_filter.mp h).2, hm i⟩
      · intro hx
        obtain ⟨hx, hx'⟩ := mem_inter.mp hx
        have h : x ∈ G.cutTips S := G.mem_cutTips.mpr
          ⟨hx', g j, mem_sdiff.mpr ⟨G.symm hx, out j hj⟩⟩
        rw [hc.cut_tips_of_order hs he hi hm hd] at h
        obtain ⟨i, hu, rfl⟩ := mem_image.mp h
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hu, G.symm hx⟩)
    rw [← card_image_of_injective (J j) hi, img]
    exact Nat.add_right_cancel ((ht j hj).trans (table_exit_card hc m hw j hj).symm)
  let e (j) (hj : j < s.length) : ↥(I j) ≃ ↥(J j) := equivOfCardEq (size j hj)
  have mem (i) : i ∈ I (b i) := mem_filter.mpr ⟨mem_univ _, rfl⟩
  let f (i) := (e (b i) (hb i) ⟨i, mem i⟩).val
  have adj (i) : g (b i) ∈ G.nb (a (f i)) :=
    (mem_filter.mp (e (b i) (hb i) ⟨i, mem i⟩).property).2
  have at_label (i j) (hj : j < s.length) (hij : b i = j) :
      f i = (e j hj ⟨i, mem_filter.mpr ⟨mem_univ _, hij⟩⟩).val := by
    subst j
    rfl
  have fi : Function.Injective f := by
    intro i k hk
    have ho (r) : g (b r) ∈ G.nb (a (f r)) \ S :=
      mem_sdiff.mpr ⟨adj r, out _ (hb r)⟩
    have hkk := ho k
    rw [← hk] at hkk
    have eq := card_le_one_iff.mp (hc.cut_one_tip hs (hm (f i)) (hd (f i))).le (ho i) hkk
    have eq' := m.inj (mem_range.mpr (hb i)) (mem_range.mpr (hb k)) eq
    rw [at_label i _ (hb k) eq', at_label k _ (hb k) rfl] at hk
    exact congrArg Subtype.val ((e (b k) (hb k)).injective (Subtype.ext hk))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi), adj⟩

end Chroma.Frame
end

/- QuadParity -/
section
/-! Parity and size constraints on both shores of a four-edge cut. -/
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V] {G H : Frame V} {S : Finset V}

theorem boundary_insert_balance (H : Frame V) (hs : S ⊆ H.verts)
    {x : V} (hx : x ∈ H.verts) (hn : x ∉ S) :
    H.boundary (insert x S) + 2 * (H.nb x ∩ S).card = H.boundary S + 3 := by
  rw [H.boundary_eq, H.boundary_eq, sum_insert hn]
  have := H.cross_insert_balance hs hx hn
  have := H.bound x
  omega

theorem boundary_parity (H : Frame V) (hs : S ⊆ H.verts) :
    H.boundary S % 2 = S.card % 2 := by
  induction S using Finset.induction_on with
  | empty => simp [boundary]
  | @insert x T hx ih =>
    obtain ⟨hv, ht⟩ := insert_subset_iff.mp hs
    rw [card_insert_of_notMem hx]
    have := H.boundary_insert_balance ht hv hx
    have := ih ht
    omega

theorem FourSide.card_even (h : H.FourSide) : Even H.verts.card := by
  rw [Nat.even_iff, ← H.boundary_parity (Subset.refl _), H.boundary_verts, h.holes]

theorem Cubic.cross_parity (hc : G.Cubic) (hs : S ⊆ G.verts) :
    G.cross S % 2 = S.card % 2 :=
  (hc.boundary hs).symm ▸ G.boundary_parity hs

theorem Cubic.even_four (hc : G.Cubic) (hs : S ⊆ G.verts) (he : G.cross S = 4) :
    Even S.card := by
  rw [Nat.even_iff, ← hc.cross_parity hs, he]

theorem Cubic.four_sizes (hc : G.Cubic) (hs : S ⊆ G.verts) (he : G.cross S = 4) :
    2 ≤ S.card ∧ Even S.card ∧ 2 ≤ (G.verts \ S).card ∧ Even (G.verts \ S).card := by
  have pos (T : Finset V) (ht : T ⊆ G.verts) (hm : G.cross T = 4) :
      2 ≤ T.card ∧ Even T.card := by
    refine ⟨?_, hc.even_four ht hm⟩
    have hn : T.card ≠ 0 := by
      intro h
      rw [card_eq_zero.mp h, cross, sum_empty] at hm
      contradiction
    have := hc.cross_parity ht
    omega
  exact ⟨(pos _ hs he).1, hc.even_four hs he, pos _ sdiff_subset ((G.cross_compl hs).trans he)⟩

theorem Crown.four_side_compl (h : G.Crown) (hs : S ⊆ G.verts)
    (ha : 4 ≤ S.card) (hb : 6 ≤ (G.verts \ S).card) (he : G.cross S = 4) :
    (G.restrict (G.verts \ S)).FourSide :=
  h.four_side sdiff_subset hb (by rwa [Finset.sdiff_sdiff_eq_self hs])
    ((G.cross_compl hs).trans he)

theorem Crown.linked_four_compl (h : G.Crown) (hs : S ⊆ G.verts)
    (ha : 4 ≤ S.card) (hb : 8 ≤ (G.verts \ S).card) (he : G.cross S = 4) :
    (G.restrict (G.verts \ S)).Linked 2 :=
  (h.four_side_compl hs ha (by omega) he).linked_two (by rw [G.restrict_verts sdiff_subset]; exact hb)

end Chroma.Frame
end

/- QuadPairOrder -/
section
/-! Orient the edge so the zeroth port meets its first vertex, then put
the two ports meeting the last vertex in increasing order. -/
namespace Chroma.Frame
open Finset QuadSheet
variable {V : Type} [DecidableEq V] {G : Frame V} {x y : V} {a : Fin 4 → V}

private theorem first_pair {σ : Equiv.Perm (Fin 4)}
    (hx : G.nb x = {y,a (σ 0),a (σ 1)}) (hy : G.nb y = {x,a (σ 2),a (σ 3)}) :
    ∃ u v, ∃ (τ : Equiv.Perm (Fin 4)), ({x,y} : Finset V) = {u,v} ∧ τ 0 = 0 ∧
      G.nb u = {v,a (τ 0),a (τ 1)} ∧ G.nb v = {u,a (τ 2),a (τ 3)} := by
  obtain ⟨i,hi⟩ := σ.surjective 0
  fin_cases i
  · exact ⟨x,y,σ,rfl,hi,hx,hy⟩
  · refine ⟨x,y,(Equiv.swap 0 1).trans σ,rfl,hi,?_,hy⟩
    change G.nb x = {y,a (σ 1),a (σ 0)}
    rw [hx,pair_comm (a (σ 0)) (a (σ 1))]
  · let e : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
    exact ⟨y,x,e.trans σ,pair_comm x y,hi,hy,hx⟩
  · let e : Equiv.Perm (Fin 4) :=
      (Equiv.swap 0 1).trans ((Equiv.swap 0 2).trans (Equiv.swap 1 3))
    refine ⟨y,x,e.trans σ,pair_comm x y,hi,?_,hx⟩
    change G.nb y = {x,a (σ 3),a (σ 2)}
    rw [hy,pair_comm (a (σ 2)) (a (σ 3))]

theorem Cubic.sorted_pair_ports (hc : G.Cubic) (he : y ∈ G.nb x)
    (hi : Function.Injective a) (hm : ∀ i, a i ∈ G.verts \ {x,y})
    (hd : ∀ i, ((G.restrict (G.verts \ {x,y})).nb (a i)).card = 2) :
    ∃ u v, ∃ (σ : Equiv.Perm (Fin 4)), ({x,y} : Finset V) = {u,v} ∧
      σ 0 = 0 ∧ σ 2 < σ 3 ∧
      G.nb u = {v,a (σ 0),a (σ 1)} ∧ G.nb v = {u,a (σ 2),a (σ 3)} := by
  obtain ⟨τ,hx,hy⟩ := hc.order_pair_ports he hi hm hd
  obtain ⟨u,v,σ,hp,h0,hu,hv⟩ := first_pair hx hy
  rcases lt_or_gt_of_ne (σ.injective.ne (by decide : (2 : Fin 4) ≠ 3)) with h | h
  · exact ⟨u,v,σ,hp,h0,h,hu,hv⟩
  refine ⟨u,v,(Equiv.swap 2 3).trans σ,hp,h0,h,hu,?_⟩
  change G.nb v = {u,a (σ 3),a (σ 2)}
  rw [hv,pair_comm (a (σ 2)) (a (σ 3))]

theorem pair_model (he : y ∈ G.nb x) :
    ∃ g : ℕ → V, (G.restrict (G.verts \ (G.verts \ {x,y}))).Models House.pp g ∧
      g 0 = x ∧ g 1 = y := by
  have hp := insert_subset (G.src he) (singleton_subset_iff.mpr (G.sub he))
  rw [Finset.sdiff_sdiff_eq_self hp]
  let g : ℕ → V := fun i => if i = 0 then x else y
  have hv : (range House.pp.length).image g = {x,y} := by
    rw [show range House.pp.length = {0,1} by decide,image_insert,image_singleton]
    rfl
  refine ⟨g,⟨(G.restrict_verts hp).trans hv.symm,card_image_iff.mp ?_,?_⟩,rfl,rfl⟩
  · rw [hv,card_pair (G.ne he),card_range]
    rfl
  intro j hj
  change j < 2 at hj
  interval_cases j
  · rw [show typed House.pp 0 = {1} by decide,image_singleton]
    change (G.restrict {x,y}).nb x = {y}
    ext z
    simp only [G.restrict_mem,mem_insert,mem_singleton]
    exact ⟨fun h => h.2.2.resolve_left (G.ne h.2.1).symm,by
      rintro rfl
      exact ⟨.inl trivial,he,.inr rfl⟩⟩
  · rw [show typed House.pp 1 = {0} by decide,image_singleton]
    change (G.restrict {x,y}).nb y = {x}
    ext z
    simp only [G.restrict_mem,mem_insert,mem_singleton]
    exact ⟨fun h => h.2.2.resolve_right (G.ne h.2.1).symm,by
      rintro rfl
      exact ⟨.inr trivial,G.symm he,.inl rfl⟩⟩

end Chroma.Frame
end

/- QuadListShort -/
section
namespace Chroma.Board.QuadMark

def schedule0 : Schedule :=
  ⟨[0,1,2],
   [.move 106037313 137528322,
   .move 139560000 139560000,
   .cut 3 6 1,
   .move 171051009 171051009],
   [1,0,2]⟩

theorem audit0 : schedule0.Valid 0 := by decide +kernel

def schedule1 : Schedule :=
  ⟨[0,1,2,5,7,8],
   [.move 36103672466515275 1199710203520362,
   .cut 12 384 1,
   .move 407901468850522113 407901468850522113,
   .move 372997506587527200 372997506587527200,
   .move 296335229689271427 296335229689271427,
   .cut 15 422 2],
   [27,19,17,25,31,23,29,21]⟩

theorem audit1 : schedule1.Valid 1 := by decide +kernel

def schedule2 : Schedule :=
  ⟨[0,1,2,4,5,8],
   [.move 261424458066330626 184764520818999361,
   .move 406810719926883459 406810719926883459,
   .move 372995167008000001 372995167008000001,
   .move 295244480836014243 295244480836014243,
   .cut 15 310 2,
   .cut 15 295 2],
   [18,16,28,30,26,20,22,24]⟩

theorem audit2 : schedule2.Valid 2 := by decide +kernel

def schedule3 : Schedule :=
  ⟨[0,1,2,5,7,8,11,13,14],
   [.move 158559360262206981350666670 121081516156020906943590861,
   .cut 48 24576 1,
   .move 677582165103132179600377857 677582165103132179600377857,
   .cut 60 27008 2,
   .move 557788827968219888969847939 557788827968219888969847939,
   .move 640104320996946105193302048 640104320996946105193302048],
   [111,63,34,110,101,127,70,120,96,99,75]⟩

theorem audit3 : schedule3.Valid 3 := by decide +kernel

def schedule4 : Schedule :=
  ⟨[0,1,2,5,7,8,11,13,14],
   [.move 318186314862750268439146957 158559360374879751850143049,
   .cut 48 24576 1,
   .move 121081516268693677442051401 318186314862750268438131118,
   .move 677582165102040398914750496 677582165102040398914750496,
   .move 677582165103132179600377857 677582165103132179600377857,
   .move 557788827856638899158030599 557788827856638899158030599],
   [112,68,80]⟩

theorem audit4 : schedule4.Valid 4 := by decide +kernel

def schedule5 : Schedule :=
  ⟨[0,1,2,4,5,8,10,11,14],
   [.move 600275502768148780038887656 600275502768148780038887656,
   .cut 5 6 1,
   .move 400510335310308142987969600 400510335310308142987969600,
   .cut 58 19504 2,
   .move 677582165103132146315396160 677582165103132146315396160,
   .move 361851520270039270891592904 361851520270039270891592904,
   .cut 63 19751 2,
   .cut 63 17719 2],
   [55,83,124,119,121,128,38,36,129,65,113,77,60,73,67,92,69,102,45,64,51,48,95,122,90,126,82,40,52,81]⟩

theorem audit5 : schedule5.Valid 5 := by decide +kernel

def schedule6 : Schedule :=
  ⟨[0,1,2,4,5,7,8,10,11],
   [.move 158567887381228101800378927 41114485032853283192441989,
   .move 676402562687980749852775555 676402562687980749852775555,
   .move 436802373165618115863918989 436802373165618115863918989,
   .move 481663064938612563989799111 481663064938612563989799111,
   .move 242053347336072734878147946 242053347336072734878147946,
   .cut 59 3125 1,
   .cut 62 3504 1,
   .cut 63 3510 2,
   .move 160912621892645141498789922 160912621892645141498789922,
   .cut 63 3509 2,
   .cut 63 3495 2,
   .cut 63 3383 2,
   .move 437977175968548207129435336 437977175968548207129435336,
   .move 38777062351793081653837360 38777062351793081653837360],
   [106,59,57,41,33,62,130,104,56,109,107,87,125,78,86,116,118,123,93,98,49,66,117,46,39,44,79,32,47,74,88,100,
   61,43,115,94,84,103,114,71,53,54,42,105]⟩

theorem audit6 : schedule6.Valid 6 := by decide +kernel

def schedule7 : Schedule :=
  ⟨[0,1,2,4,5,7,8,10,11],
   [.move 601455293927736189048201446 637761955628733021943934281,
   .move 436809684994893211437676972 437973555793948775533450340,
   .move 640104320885379866102433824 640104320885379866102433824,
   .move 556617645416557041371192582 556617645416557041371192582,
   .move 601444326184372115603890375 637750987885368948499623210,
   .cut 61 3462 1,
   .move 158577639722176818094482794 481647333210940244841995464,
   .cut 63 3495 2,
   .move 437980867623221740769907843 437980867623221740769907843,
   .move 637750987885368948499623210 601444326184372115603890375],
   [108,58,85,91,97,89,35,37,72,50,76]⟩

theorem audit7 : schedule7.Valid 7 := by decide +kernel

end Chroma.Board.QuadMark
end

/- QuadOrderBound -/
section
/-! The bound on the total order comes from deleting a non-triangular
edge. In particular it does not presuppose the small-cut conclusion. -/
namespace Chroma.Frame
open Finset QuadSheet
variable {V : Type} [DecidableEq V] {G : Frame V}

private theorem Crown.no_small_pair (h : G.Crown) (fin : Closures V)
    {u v : V} (he : v ∈ G.nb u)
    {n x : ℕ} {xs : List ℕ} {f : ℕ → V} (hs : xs ∈ QuadSheet.blocks n) (hx : x ∈ xs)
    (m : (G.restrict (G.verts \ {u,v})).Models (table n (number n x)) f) :
    False := by
  have r := ready hs hx
  obtain ⟨z,w,σ,hp,h0,hlt,hz,hw⟩ :=
    h.cubic.sorted_pair_ports he (r.named m).1
      (fun i => (mem_inter.mp ((r.named m).2 i)).2) (r.double m)
  rw [hp] at m
  have hzw : w ∈ G.nb z := by rw [hz]; exact mem_insert_self _ _
  obtain ⟨g,m',hg0,hg1⟩ := pair_model hzw
  have hnb (i : Fin 4) :
      (g ∘ pairTips) i ∈ G.nb ((f ∘ ports n x) (σ i)) := by
    apply G.symm
    fin_cases i
    · change (f ∘ ports n x) (σ 0) ∈ G.nb (g 0)
      rw [hg0,hz]; simp
    · change (f ∘ ports n x) (σ 1) ∈ G.nb (g 0)
      rw [hg0,hz]; simp
    · change (f ∘ ports n x) (σ 2) ∈ G.nb (g 1)
      rw [hg1,hw]; simp
    · change (f ∘ ports n x) (σ 3) ∈ G.nb (g 1)
      rw [hg1,hw]; simp
  have hb : ∀ i, pairTips i < House.pp.length := by decide
  rcases fin.pp hs hx m σ h0 hlt with ho | ho
  · exact h.least.bad (r.attach m m' (by unfold WellFormed; decide) hb hnb ho)
  have seam : G.Shore (G.restrict (G.verts \ {z,w})) (f ∘ (ports n x ∘ σ))
      (g ∘ pairTips) := r.seam m m' hb hnb
  apply h.least.not_exceptional (ho G ?_)
  exact seam.pair_whole sdiff_subset m r.wf (fun i => r.in_range (σ i)) m'
    (by rw [hg0,hg1]; exact hz) (by rw [hg0,hg1]; exact hw)

theorem Crown.sixteen_of_eight (h : G.Crown) (book : Catalogue V) (fin : Closures V)
    (hn : 8 ≤ G.verts.card) : 16 ≤ G.verts.card := by
  by_contra hw
  obtain ⟨u,v,he,_,hs,hn'⟩ := h.delete_edge hn
  have heven := hs.card_even
  rw [Nat.even_iff] at heven
  obtain ⟨xs,hxs,x,hx,f,m⟩ := book.pick hs rfl (by omega) (by omega)
  exact h.no_small_pair fin he hxs hx m

end Chroma.Frame
end

/- QuadFourPoints -/
section
/-! The two possible four-point complements together with their
prescribed lists of incoming endpoints. -/
namespace Chroma.Frame
open Finset QuadSheet
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V} {a : Fin 4 → V}

theorem Cubic.small_four_ports (hc : G.Cubic) (hs : S ⊆ G.verts)
    (hn : (G.verts \ S).card = 4) (he : G.cross S = 4) (hi : Function.Injective a)
    (hm : ∀ i, a i ∈ S) (hd : ∀ i, ((G.restrict S).nb (a i)).card = 2) :
    (∃ g, (G.restrict (G.verts \ S)).Models House.square g ∧
      ∃ σ : Equiv.Perm (Fin 4), ∀ i, (g ∘ squareTips) i ∈ G.nb (a (σ i))) ∨
    (∃ g, (G.restrict (G.verts \ S)).Models House.pt g ∧
      ∃ σ : Equiv.Perm (Fin 4), ∀ i, (g ∘ ptTips) i ∈ G.nb (a (σ i))) := by
  have hv : (G.restrict (G.verts \ S)).verts.card = 4 := by
    rw [G.restrict_verts sdiff_subset, hn]
  have hh : (G.restrict (G.verts \ S)).holes = 4 := by
    rw [G.holes_restrict sdiff_subset, hc.boundary sdiff_subset, G.cross_compl hs, he]
  rcases four_point_shape hv hh with ⟨g, m⟩ | ⟨g, m⟩
  · refine .inl ⟨g, m, hc.order_model_tips hs he hi hm hd m ?_ ?_ ?_⟩
    · unfold WellFormed; decide
    · decide
    · decide
  · refine .inr ⟨g, m, hc.order_model_tips hs he hi hm hd m ?_ ?_ ?_⟩
    · unfold WellFormed; decide
    · decide
    · decide

end Chroma.Frame
end

/- QuadListMax -/
section
namespace Chroma.Board.QuadMark

def schedule18 : Schedule :=
  ⟨[0,1,2,4,5,8,10,11,14,16,17,20],
   [.move 130010287927738376278317479699925620 130010287927738376278317479699925620,
   .move 856191128299779852005152274701620355 856191128299779852005152274701620355,
   .cut 248 1264640 1,
   .move 1383171691763700179920714943059671 1383171691763700179920714943059671,
   .cut 247 1261875 1,
   .cut 255 1264950 2,
   .cut 255 1264949 2,
   .cut 255 1263927 2,
   .cut 255 1262903 2,
   .cut 255 1264935 2,
   .cut 255 1264919 2,
   .cut 255 1264695 2,
   .cut 255 1199415 2],
   [240,241,199,201,389,395,219,220,185,194,261,225,728,338,460,708,691,418,317,709,508,721,475,478,329,512,1025,482,156,242,243,189,
   198,740,741,745,748,548,756,757,584,834,854,916,795,761,831,419,922,934,947,426,952,991,987,820,463,994,647,179,180,273,274,758,
   759,828,832,547,909,780,554,835,836,989,999,409,750,866,844,404,858,772,585,901,464,928,191,188,825,755,829,808,1028,933,457,929,
   931,974,472,649,264,234,949,984,914,784,452,981,655,807,483,380,311,294,685,711,1001,890,503,378,520,800,958,218,564,289,346,527,
   256,570,849,937,363,618,343,278,946,223,833,313,316,197,396,399,204,184,186,244,337,341,262,203,397,509,425,373,510,461,157,181,
   182,215,760,763,796,910,867,932,786,766,785,410,743,883,413,589,192,246,853,798,577,746,742,1022,993,936,466,620,985,955,424,627,
   349,314,950,839,881,813,372,897,622,361,227,206,698,467,990,567,480,250,147,258,260,293,310,391,288,347,272,213,450,453,339,1027,
   944,988,982,837,205,827,976,226,962,804,660,376,421,319,556,969,895,694,751,843,255,629,848,362,469,1023,231,580,221,263,224,398,
   456,353,388,474,159,268,228,781,767,771,783,458,824,271,699,979,561,468,269,735,229,356,403,162,734,563,702,540]⟩

theorem audit18 : schedule18.Valid 18 := by decide +kernel

end Chroma.Board.QuadMark
end

/- QuadRemainder -/
section
/-! Once the total order is at least sixteen, a four-point complement
would leave exactly twelve vertices. A six-point complement would
leave ten or twelve. All three cases have a compatible colouring. -/
namespace Chroma.Frame
open Finset QuadSheet
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}

theorem Crown.four_remainder (h : G.Crown) (book : Catalogue V) (fin : Closures V)
    (hs : S ⊆ G.verts) (ha : 6 ≤ S.card) (hb : S.card ≤ 12)
    (he : G.cross S = 4) : 8 ≤ (G.verts \ S).card := by
  have ht := card_sdiff_add_card_eq_card hs
  obtain ⟨_,he1,hm,he2⟩ := h.cubic.four_sizes hs he
  rw [Nat.even_iff] at he1 he2
  have hn := h.sixteen_of_eight book fin (by omega)
  by_contra hw
  have hd := h.four_side hs ha (by omega) he
  obtain ⟨xs,hxs,x,hx,f,m⟩ := book.pick hd (congrArg card (G.restrict_verts hs)) ha hb
  have r := ready hxs hx
  have hi := (r.named m).1
  have hv (i) := (mem_inter.mp ((r.named m).2 i)).2
  apply h.least.bad
  rcases show (G.verts \ S).card = 4 ∨ (G.verts \ S).card = 6 by omega with h4 | h6
  · have hn12 : S.card = 12 := by omega
    rcases h.cubic.small_four_ports hs h4 he hi hv (r.double m) with
      ⟨g,m',σ,hσ⟩ | ⟨g,m',σ,hσ⟩
    · exact r.attach m m' (by unfold WellFormed; decide) (by decide) hσ
        (fin.sq hxs hx m σ hn12)
    · exact r.attach m m' (by unfold WellFormed; decide) (by decide) hσ
        (fin.pt hxs hx m σ hn12)
  have hn10 : S.card = 10 ∨ S.card = 12 := by omega
  have hd' := h.four_side_compl hs (by omega) (by omega) he
  have hsz : (G.restrict (G.verts \ S)).verts.card = 6 := by
    rw [G.restrict_verts sdiff_subset,h6]
  obtain ⟨ys,hys,y,hy,g,m'⟩ := book.pick hd' hsz (by decide) (by decide)
  have r' := ready hys hy
  obtain ⟨σ,hσ⟩ := h.cubic.order_model_tips hs he hi hv (r.double m) m' r'.wf
    r'.in_range r'.tip_count
  exact r.attach m m' r'.wf r'.in_range hσ (fin.six hxs hx m σ hn10 hys hy)

end Chroma.Frame
end

/- QuadSpan -/
section
namespace Chroma.Board
open QuadMark

private theorem quad_checks :
    ∀ j < quadCores.length, ∃ s : Schedule, s.Valid j := by
  intro j hj
  change j < 24 at hj
  interval_cases j
  · exact ⟨_,audit0⟩
  · exact ⟨_,audit1⟩
  · exact ⟨_,audit2⟩
  · exact ⟨_,audit3⟩
  · exact ⟨_,audit4⟩
  · exact ⟨_,audit5⟩
  · exact ⟨_,audit6⟩
  · exact ⟨_,audit7⟩
  · exact ⟨_,audit8⟩
  · exact ⟨_,audit9⟩
  · exact ⟨_,audit10⟩
  · exact ⟨_,audit11⟩
  · exact ⟨_,audit12⟩
  · exact ⟨_,audit13⟩
  · exact ⟨_,audit14⟩
  · exact ⟨_,audit15⟩
  · exact ⟨_,audit16⟩
  · exact ⟨_,audit17⟩
  · exact ⟨_,audit18⟩
  · exact ⟨_,audit19⟩
  · exact ⟨_,audit20⟩
  · exact ⟨_,audit21⟩
  · exact ⟨_,audit22⟩
  · exact ⟨_,audit23⟩

/-- On the short cores, four holes and the boundary condition restrict
the exact lengths of the arms to the recorded representatives. -/
theorem quad_marks {V : Type} [DecidableEq V] {G : Frame V}
    (R : G.Routes) (hs : G.FourSide) (hl : G.Linked 2) (hj : G.joints.Nonempty)
    (hc : ∃ P ∈ quadCores, ∃ w, ({P with span := w} : Board).Occurs R) :
    ∃ z ∈ quadMarks, (quadBoard z).Occurs R :=
  span_cases quad_checks hs hl hj hc

end Chroma.Board
end
