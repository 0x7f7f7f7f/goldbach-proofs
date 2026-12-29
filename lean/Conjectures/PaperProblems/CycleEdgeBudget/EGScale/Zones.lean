import Conjectures.PaperProblems.CycleEdgeBudget.EGDynamic.Pack

namespace CyclePartitionProof

/-!
# Routing requests that span a family of disjoint vertex sets

Each request belongs to a single piece but a group can span many pieces.
Keep exact edge sets on the smaller vertex types to control expansion
after routing.
-/

open Finset SimpleGraph

namespace EGScale.Routing
open PrefixSelection.Routing

variable {V I T : Type*} [DecidableEq V] {G : SimpleGraph V}

structure Zone (G : SimpleGraph V) (k z b : ℕ) where
  pts : Finset V
  graph : SimpleGraph ↥pts
  dec : DecidableRel graph.Adj
  embeds : ∀ {x y}, graph.Adj x y → G.Adj x.val y.val
  d : ℕ
  L : ℕ
  expansion : letI := dec; Growth.Expands graph d
  two : 2 ≤ pts.card
  length : 6 * Real.sqrt ((pts.card:ℝ) / d) + 4 ≤ L
  minimum : 144 ≤ d
  width : 16*(k+z+b*L+1) ≤ d
  area : 64*(pts.card*k*L) ≤ d*d

structure Delivered (q : I → Demand V T) (Q : Paths G q) : Prop where
  path : ∀ i, (Q i).IsPath
  length : ∀ i, 2 ≤ (Q i).length
  avoid : ∀ i, Disjoint (inside (Q i)) (q i).avoid
  apart : Pairwise fun i j => Disjoint (used (Q i)) (used (Q j))
  team : ∀ i j, i ≠ j → (q i).team = (q j).team → Disjoint (inside (Q i)) (inside (Q j))

variable {k z b : ℕ}

namespace Zone

def incl (Z : Zone G k z b) : Z.graph →g G := ⟨Subtype.val,fun h => Z.embeds h⟩

def owns (Z : Zone G k z b) (a : Demand V T) : Prop := a.src ∈ Z.pts ∧ a.dst ∈ Z.pts

def restrict (Z : Zone G k z b) (a : Demand V T) (h : Z.owns a) :
    Demand ↥Z.pts T :=
  ⟨⟨a.src,h.1⟩,⟨a.dst,h.2⟩,fun he => a.ne (congrArg Subtype.val he),
    univ.filter (fun v => v.val ∈ a.avoid),a.team⟩

theorem avoid_size (Z : Zone G k z b) (a : Demand V T) (h : Z.owns a) :
    (Z.restrict a h).avoid.card ≤ a.avoid.card := by
  have sub : (Z.restrict a h).avoid.image Subtype.val ⊆ a.avoid := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hv).2
  simpa only [card_image_of_injective _ Subtype.val_injective] using card_le_card sub

variable {Z : Zone G k z b}

lemma interior {x y : ↥Z.pts} {p : Z.graph.Walk x y} {v : V}
    (hv : v ∈ inside (p.map Z.incl)) : ∃ u ∈ inside p, u.val = v := by
  obtain ⟨hy,hx,h⟩ := mem_inside.mp hv
  rw [Walk.support_map] at h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact ⟨u,mem_inside.mpr ⟨fun e => hy (congrArg _ e),fun e => hx (congrArg _ e),hu⟩,rfl⟩

lemma map_edges {x y : ↥Z.pts} (p : Z.graph.Walk x y) :
    used (p.map Z.incl) = (used p).image (Sym2.map Subtype.val) := by
  ext e
  simp only [mem_used,Walk.edges_map,List.mem_map,mem_image]
  rfl

variable [Fintype I]

theorem volume (q : I → Demand V T) [Fintype V] (cap : ∀ v, hits q univ v ≤ k) :
    (univ : Finset I).card ≤ Fintype.card V * k := by
  have hs (a : I) : (∑ v, if v = (q a).src ∨ v = (q a).dst then 1 else 0) ≥ 1 := by
    apply le_trans _ (single_le_sum (s := univ) (f := fun v =>
      if v = (q a).src ∨ v = (q a).dst then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ (q a).src))
    simp
  calc
    _ = ∑ _ : I, 1 := by simp
    _ ≤ ∑ v, hits q univ v := by
      simp only [hits,card_filter]
      rw [sum_comm]
      exact sum_le_sum fun i _ => hs i
    _ ≤ ∑ _ : V, k := sum_le_sum fun v _ => cap v
    _ = _ := by simp

variable [DecidableEq I] [DecidableEq T]

/-- Edge certificate on the smaller type and an exact expression for
its image back in the original graph. -/
def Certificate (Z : Zone G k z b) (S : Finset (Sym2 V)) : Prop :=
  ∃ E : Finset (Sym2 ↥Z.pts), (∀ e ∈ E, e ∈ Z.graph.edgeSet) ∧
    E.image (Sym2.map Subtype.val) = S ∧
    ∀ v, 4*(adjacentIn E v).card ≤ Z.d+8+4*k

theorem local_pack (Z : Zone G k z b) (q : I → Demand V T)
    (own : ∀ i, Z.owns (q i))
    (load : ∀ v, hits q univ v ≤ k)
    (avoid : ∀ i, (q i).avoid.card ≤ z)
    (teams : ∀ i, (univ.filter fun j => (q i).team = (q j).team).card ≤ b) :
    ∃ Q : Paths G q, Delivered q Q ∧ Z.Certificate (edges univ Q) ∧
      ∀ i v, v ∈ (Q i).support → v ∈ Z.pts := by
  let d (i) := Z.restrict (q i) (own i)
  have hv (v) : hits d univ v ≤ k := by
    apply le_trans _ (load v.val)
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (mem_filter.mp hi).2.imp (congrArg Subtype.val) (congrArg Subtype.val)
  have area := Z.area
  rw [← Fintype.card_coe] at area
  let _ := Z.dec
  have he : EGSharp.ExpandsOn Z.graph univ Z.d := fun X _ => Z.expansion X
  have hn : 2 ≤ Fintype.card ↥Z.pts := by simpa only [Fintype.card_coe] using Z.two
  have hmin (v) : (Z.d:ℝ) ≤ ((Z.graph.neighborFinset v ∩ univ).card : ℝ) := by
    rw [inter_univ, card_neighborFinset_eq_degree]
    exact Z.expansion.degree hn v
  have hw : 12*(k + z + b*Z.L + 4) ≤ Z.d := by
    have := Z.width
    have := Z.minimum
    omega
  have ha : 48*((univ : Finset I).card * Z.L) ≤ Z.d^2 := by
    rw [sq]
    exact (Nat.mul_le_mul (by decide : 48 ≤ 64) (Nat.mul_le_mul_right _ (volume d hv))).trans area
  have hL : 6 * Real.sqrt (((univ : Finset ↥Z.pts).card:ℝ) / Z.d) + 4 ≤ Z.L := by
    simpa only [card_univ, Fintype.card_coe] using Z.length
  obtain ⟨P,hp,hbound⟩ := EGSharp.Dynamic.pack he hmin
    (by have := Z.minimum; exact_mod_cast (show 0 < Z.d by omega)) hL
    d univ ∅ (k := k) (Δ := 0) (z := z) (b := b)
    (by rw [Nat.cast_zero, add_zero]; exact_mod_cast hw)
    (by exact_mod_cast ha)
    hv (by simp [adjacentIn]) (fun i _ => (Z.avoid_size _ (own i)).trans (avoid i))
    (fun i _ => teams i)
  have cap (v) : 4*(adjacentIn (edges univ P) v).card ≤ Z.d+8+4*k := by
    exact_mod_cast hbound v
  let Q : Paths G q := fun i => (P i).map Z.incl
  have eq (i) : used (Q i) = (used (P i)).image (Sym2.map Subtype.val) := map_edges (Z := Z) (P i)
  refine ⟨Q,⟨?_,?_,?_,?_,?_⟩,⟨edges univ P,?_,?_,cap⟩,?_⟩
  · intro i
    exact (hp.valid i (mem_univ _)).simple.map (show Function.Injective Z.incl from
      Subtype.val_injective)
  · intro i
    exact (hp.valid i (mem_univ _)).low.trans (Walk.length_map Z.incl (P i)).symm.le
  · intro i
    apply Finset.disjoint_left.mpr
    intro v h1 h2
    obtain ⟨w,hw,rfl⟩ := interior (Z := Z) (p := P i) h1
    exact Finset.disjoint_left.mp (hp.valid i (mem_univ _)).avoids hw
      (mem_filter.mpr ⟨mem_univ _,h2⟩)
  · intro i j hij
    rw [eq,eq]
    apply Finset.disjoint_left.mpr
    intro e hi hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,he⟩ := mem_image.mp hj
    obtain rfl := Sym2.map.injective Subtype.val_injective he
    exact Finset.disjoint_left.mp (hp.separate i (mem_univ _) j (mem_univ _) hij) hu hv
  · intro i j hij ht
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a,ha,rfl⟩ := interior (Z := Z) (p := P i) hi
    obtain ⟨b,hb,he⟩ := interior (Z := Z) (p := P j) hj
    obtain rfl := Subtype.ext he
    exact Finset.disjoint_left.mp (hp.teams i (mem_univ _) j (mem_univ _) hij ht) ha hb
  · intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact (P i).edges_subset_edgeSet (mem_used.mp hi)
  · ext e
    simp only [edges,eq,mem_image,mem_biUnion,mem_univ,true_and]
    exact ⟨fun ⟨r,⟨i,h⟩,e⟩ => ⟨i,r,h,e⟩,fun ⟨i,r,h,e⟩ => ⟨r,⟨i,h⟩,e⟩⟩
  · intro i v hv
    change v ∈ ((P i).map Z.incl).support at hv
    rw [Walk.support_map] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact u.property

end Zone
end EGScale.Routing

end CyclePartitionProof
