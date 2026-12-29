import Conjectures.PaperProblems.CycleEdgeBudget.EGDynamic.Balls

namespace CyclePartitionProof

/-!
# One fresh path through a sample

Delete the forbidden vertices and both endpoints, then remove the blocked
edges. The surviving set still has half the original cut constant. Pick
one available neighbour of each endpoint before joining them internally,
so even coinciding neighbours give a path of length at least two.
-/

open Finset SimpleGraph PrefixSelection.Routing

namespace EGSharp.Dynamic

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S A : Finset V} {q L : ℝ} {x y : V}

private def rows (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (F : Finset (Sym2 V)) (v : V) :=
  (G.neighborFinset v ∩ A) \ adjacentIn F v

private theorem surviving (he : ExpandsOn G S q)
    (hmin : ∀ v, q ≤ ((G.neighborFinset v ∩ S).card : ℝ))
    (D : Finset V) (F : Finset (Sym2 V))
    (budget : ∀ v, (D.card:ℝ) + (adjacentIn F v).card ≤ q/2) :
    Wide (S \ D) (rows G (S \ D) F) q := by
  let N := rows G (S \ D) F
  have loss (v : V) (X : Finset V) :
      ((G.neighborFinset v ∩ (S \ X)).card : ℝ) ≤ ((N v \ X).card : ℝ) + q/2 := by
    have sub : G.neighborFinset v ∩ (S \ X) ⊆ (N v \ X) ∪ D ∪ adjacentIn F v := by
      intro w hw
      simp only [N,rows,mem_inter,mem_sdiff,mem_union] at hw ⊢
      tauto
    have count : (G.neighborFinset v ∩ (S \ X)).card ≤
        (N v \ X).card + D.card + (adjacentIn F v).card :=
      (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    have hr : ((G.neighborFinset v ∩ (S \ X)).card : ℝ) ≤
        ((N v \ X).card : ℝ) + D.card + (adjacentIn F v).card := by exact_mod_cast count
    linarith only [hr,budget v]
  refine ⟨fun _ _ hw => (mem_inter.mp (mem_sdiff.mp hw).1).2, ?_, ?_⟩
  · intro v
    have hv := loss v ∅
    rw [sdiff_empty,sdiff_empty] at hv
    change q/2 ≤ ((N v).card : ℝ)
    linarith only [hv,hmin v]
  intro X hX hh
  have hXS : X ⊆ S := hX.trans sdiff_subset
  have hS : 2*X.card ≤ S.card := hh.trans (card_le_card sdiff_subset)
  have hsmall : (X.card : ℝ) ≤ (S \ X).card := by
    rw [Nat.cast_le,card_sdiff_of_subset hXS]
    omega
  have hc := he (S \ X) sdiff_subset
  rw [Finset.sdiff_sdiff_eq_self hXS,min_eq_right hsmall] at hc
  have hl := sum_le_sum (s := X) (fun v _ => loss v X)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hl
  change q/2*(X.card : ℝ) ≤ ∑ v ∈ X, ((N v \ X).card : ℝ)
  linarith only [hc,hl]

variable {F : Finset (Sym2 V)}

private theorem row_mem {v w : V} (hw : w ∈ rows G A F v) :
    G.Adj v w ∧ w ∈ A ∧ s(v,w) ∉ F := by
  simpa [rows,and_assoc] using hw

private theorem walk_in_ball (hx : x ∈ A) {i : ℕ} {v : V}
    (hv : v ∈ ball (rows G A F) x i) :
    ∃ p : G.Walk v x, p.length ≤ i ∧ (∀ z ∈ p.support, z ∈ A) ∧
      (∀ e ∈ p.edges, e ∉ F) := by
  induction i generalizing v with
  | zero =>
    have : v = x := by simpa [ball] using hv
    subst v
    exact ⟨.nil,by simp [hx]⟩
  | succ i ih =>
    rw [ball,mem_union] at hv
    rcases hv with hv | hv
    · obtain ⟨p,hl,hs,hf⟩ := ih hv
      exact ⟨p,Nat.le_succ_of_le hl,hs,hf⟩
    obtain ⟨u,hu,hv⟩ := mem_biUnion.mp hv
    obtain ⟨huv,hvA,hvf⟩ := row_mem hv
    obtain ⟨p,hl,hs,hf⟩ := ih hu
    refine ⟨p.cons huv.symm,by simpa using hl,?_,?_⟩
    · intro z hz
      rw [Walk.support_cons,List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hvA
      exact hs z hz
    intro e he
    rw [Walk.edges_cons,List.mem_cons] at he
    rcases he with rfl | he
    · rw [Sym2.eq_swap]
      exact hvf
    exact hf e he

private theorem internal_path (h : Wide A (rows G A F) q) (hx : x ∈ A) (hy : y ∈ A)
    (hq : 0 < q) {t : ℕ} (ht : A.card ≤ t) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ 2*radius t q ∧
      (∀ z ∈ p.support, z ∈ A) ∧ (∀ e ∈ p.edges, e ∉ F) := by
  obtain ⟨_,hvx,hvy⟩ := h.meet hx hy hq ht
  obtain ⟨p,hp,hs,hf⟩ := walk_in_ball hx hvx
  obtain ⟨r,hr,hs',hf'⟩ := walk_in_ball hy hvy
  let P := p.reverse.append r
  refine ⟨P.bypass,P.bypass_isPath,P.length_bypass_le_length.trans ?_,?_,?_⟩
  · unfold P
    rw [Walk.length_append,Walk.length_reverse]
    omega
  · intro z hz
    have hz' := P.support_bypass_subset_support hz
    unfold P at hz'
    rw [Walk.mem_support_append_iff,
      Walk.support_reverse,List.mem_reverse] at hz'
    exact hz'.elim (hs z) (hs' z)
  intro e he
  have he' := P.edges_bypass_subset_edges he
  unfold P at he'
  rw [Walk.edges_append,List.mem_append,
    Walk.edges_reverse,List.mem_reverse] at he'
  exact he'.elim (hf e) (hf' e)

/-- A dynamic route only charges the current forbidden degree once. -/
theorem route (he : ExpandsOn G S q)
    (hmin : ∀ v, q ≤ ((G.neighborFinset v ∩ S).card : ℝ))
    (hq : 0 < q) (hL : 4*Real.sqrt ((S.card:ℝ)/q)+4 ≤ L)
    (W : Finset V) (F : Finset (Sym2 V)) (hne : x ≠ y)
    (budget : ∀ v, (W.card : ℝ) + 2 + (adjacentIn F v).card ≤ q/2) :
    ∃ p : G.Walk x y, Good S W F ⌊L⌋₊ p := by
  let D := insert x (insert y W)
  let A := S \ D
  have hd : (D.card : ℝ) ≤ (W.card:ℝ) + 2 := by
    have h1 := card_insert_le y W
    have h2 := card_insert_le x (insert y W)
    exact_mod_cast (show D.card ≤ W.card + 2 by unfold D; omega)
  have hw : Wide A (rows G A F) q :=
    surviving he hmin D F (fun v => by linarith only [hd,budget v])
  have pick (v : V) : ∃ a, G.Adj v a ∧ a ∈ A ∧ s(v,a) ∉ F := by
    have hpos : 0 < ((rows G A F v).card : ℝ) := (half_pos hq).trans_le (hw.large v)
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    exact ⟨a,row_mem ha⟩
  obtain ⟨a,hxa,ha,hfx⟩ := pick x
  obtain ⟨b,hyb,hb,hfy⟩ := pick y
  obtain ⟨p,hp,hl,hs,hf⟩ := internal_path hw ha hb hq
    (show A.card ≤ S.card from card_le_card sdiff_subset)
  have hpy : y ∉ p.reverse.support := by
    rw [Walk.support_reverse,List.mem_reverse]
    exact fun h => (mem_sdiff.mp (hs _ h)).2 (by simp [D])
  let r := (p.reverse.cons hyb).reverse
  have hr : r.IsPath := (hp.reverse.cons (h := hyb) hpy).reverse
  have sr (z : V) (hz : z ∈ r.support) : z = y ∨ z ∈ A := by
    simp only [r,Walk.support_reverse,List.mem_reverse,Walk.support_cons,List.mem_cons] at hz
    exact hz.imp_right (hs z)
  have hrx : x ∉ r.support := by
    intro hx
    exact (mem_sdiff.mp ((sr x hx).resolve_left hne)).2 (by simp [D])
  have hm {z : V} (hz : z ∈ inside (r.cons hxa)) : z ∈ S ∧ z ∉ W := by
    obtain ⟨hzy,hzx,hz⟩ := mem_inside.mp hz
    rw [Walk.support_cons,List.mem_cons] at hz
    obtain ⟨hzS,hzD⟩ := mem_sdiff.mp ((sr z (hz.resolve_left hzx)).resolve_left hzy)
    exact ⟨hzS,fun hw' => hzD (by simp [D,hw'])⟩
  refine ⟨r.cons hxa,hr.cons hrx,?_,?_,fun _ hz => (hm hz).1,
    disjoint_left.mpr (fun _ hz => (hm hz).2),disjoint_left.mpr ?_⟩
  · simp [r]
  · simp only [r,Walk.length_cons,Walk.length_reverse]
    have hbnd := radius_bound S.card hL
    omega
  intro e he'
  simp only [mem_used,r,Walk.edges_cons,Walk.edges_reverse,List.mem_reverse,
    List.mem_cons] at he'
  rcases he' with rfl | rfl | he'
  · exact hfx
  · exact hfy
  exact hf _ he'

end EGSharp.Dynamic

end CyclePartitionProof
