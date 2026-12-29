import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Chain

namespace CyclePartitionProof

/-!
# Reversing selected halves of one path

Each half is traversed from the old endpoint to the marked vertex.
Changing an arm preserves its entire vertex set.
-/

open Finset SimpleGraph

namespace PrefixSelection.Exchange

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x a b : V}
  {p : G.Walk a x} {q : G.Walk b x} {j : V × V}

def hooks (p : G.Walk a x) : Finset (V × V) :=
  if a = x then ∅ else {(a,p.penultimate)}

lemma hook_iff : j ∈ hooks p ↔ a ≠ x ∧ j = (a,p.penultimate) := by
  by_cases h : a = x <;> simp [hooks,h]

lemma hook_edge (hj : j ∈ hooks p) : s(x,j.2) ∈ p.edges := by
  obtain ⟨hn,rfl⟩ := hook_iff.mp hj
  rw [Sym2.eq_swap]
  exact p.mk_penultimate_end_mem_edges (Walk.not_nil_of_ne hn)

lemma hook_head (hj : j ∈ hooks p) : j.2 ∈ p.support.dropLast := by
  obtain ⟨hn,rfl⟩ := hook_iff.mp hj
  exact Walk.penultimate_mem_dropLast_support (Walk.not_nil_of_ne hn)

lemma hook_inj (hp : (p.append q.reverse).IsPath) :
    Set.InjOn (fun j : V × V => j.2) ↑(hooks p ∪ hooks q) := by
  have dis := ((p.isPath_append' q.reverse).mp hp).2.2
  have sep {i j : V × V} (hi : i ∈ hooks p) (hj : j ∈ hooks q) : i.2 ≠ j.2 := by
    intro he
    have hv := hook_head hi
    rw [he] at hv
    exact dis hv (by simpa using List.mem_of_mem_dropLast (hook_head hj))
  intro i hi j hj he
  change i.2 = j.2 at he
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact (hook_iff.mp hi).2.trans (hook_iff.mp hj).2.symm
  · exact (sep hi hj he).elim
  · exact (sep hj hi he.symm).elim
  · exact (hook_iff.mp hi).2.trans (hook_iff.mp hj).2.symm

lemma dis_hooks (hp : (p.append q.reverse).IsPath) : Disjoint (hooks p) (hooks q) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact ((p.isPath_append' q.reverse).mp hp).2.2 (hook_head hi)
    (by simpa using List.mem_of_mem_dropLast (hook_head hj))

/-- The two count identities record precisely one exchanged endpoint
and one exchanged edge if the arm was selected. Empty arms are left alone. -/
lemma flip (hp : p.IsPath) (U : Finset (V × V)) (hu : U ⊆ hooks p)
    (ha : ∀ j ∈ U, G.Adj x j.1) :
    ∃ (a' : V) (r : G.Walk a' x), r.IsPath ∧ (a' = x ↔ a = x) ∧
      (∀ v, v ∈ r.support.dropLast ↔ v ∈ p.support.dropLast) ∧
      (∀ v, bit a' v + (∑ j ∈ U, bit j.1 v) = bit a v + (∑ j ∈ U, bit j.2 v)) ∧
      ∀ e, r.edges.count e + (∑ j ∈ U, bit s(x,j.2) e) =
        p.edges.count e + (∑ j ∈ U, bit s(x,j.1) e) := by
  rcases U.eq_empty_or_nonempty with rfl|⟨j,hj⟩
  · exact ⟨a,p,hp,by simp⟩
  obtain ⟨hn,rfl⟩ := hook_iff.mp (hu hj)
  have eq : U = {(a,p.penultimate)} := by
    ext i
    exact ⟨fun h => mem_singleton.mpr (hook_iff.mp (hu h)).2,
      fun h => (mem_singleton.mp h).symm ▸ hj⟩
  have h1 := p.adj_penultimate (Walk.not_nil_of_ne hn)
  have h2 : G.Adj x a := ha _ hj
  have hold : (p.dropLast.concat h1).IsPath := by rwa [Walk.concat_dropLast]
  obtain ⟨hs,ho⟩ := (Walk.isPath_concat h1).mp hold
  let r := p.dropLast.reverse.concat h2.symm
  have hs' := p.dropLast.isPath_reverse_iff.mpr hs
  refine ⟨_,r,hs'.concat (by simpa only [Walk.support_reverse,List.mem_reverse] using ho) _,iff_of_false h1.ne hn,?_,?_,?_⟩
  · intro v
    rw [show r.support = p.dropLast.reverse.support ++ [x] from Walk.support_concat _ _,
      List.dropLast_concat,Walk.support_reverse,List.mem_reverse,
      Walk.support_dropLast (Walk.not_nil_of_ne hn)]
  · intro v
    simp [eq,add_comm]
  · intro e
    have steps : p.edges.count e = p.dropLast.edges.count e + bit s(x,p.penultimate) e := by
      have hh := Walk.edges_concat p.dropLast h1
      rw [Walk.concat_dropLast] at hh
      rw [hh]
      simp [bit,List.count_cons,Sym2.eq_swap (a := p.penultimate) (b := x)]
    simp only [eq,sum_singleton,steps]
    simp [r,bit,List.count_cons,Sym2.eq_swap (a := a) (b := x), add_right_comm]

omit [DecidableEq V] in
lemma drop_start (p : G.Walk a x) (ha : a ≠ x) : a ∈ p.support.dropLast := by
  have h : a ∈ p.support.dropLast ++ [x] := by
    rw [p.dropLast_support_concat]
    exact p.start_mem_support
  exact (List.mem_append.mp h).resolve_right (fun h => ha (List.mem_singleton.mp h))

omit [DecidableEq V] in
lemma pair_paths {a' b' : V} {r : G.Walk a' x} {s : G.Walk b' x}
    (hp : (p.append q.reverse).IsPath) (hn : a ≠ b)
    (hr : r.IsPath) (har : a' = x ↔ a = x)
    (hur : ∀ v, v ∈ r.support.dropLast ↔ v ∈ p.support.dropLast)
    (hs : s.IsPath) (hbs : b' = x ↔ b = x)
    (hus : ∀ v, v ∈ s.support.dropLast ↔ v ∈ q.support.dropLast) :
    (r.append s.reverse).IsPath ∧ a' ≠ b' := by
  have dis := ((p.isPath_append' q.reverse).mp hp).2.2
  have newDis : r.support.dropLast.Disjoint s.reverse.support := by
    intro v h1 h2
    have hv : v ∈ s.support.dropLast ++ [x] := by
      rw [s.dropLast_support_concat]
      simpa using h2
    apply dis ((hur v).mp h1)
    have hh : v ∈ q.support.dropLast ++ [x] := by simpa only [List.mem_append,hus] using hv
    rw [q.dropLast_support_concat] at hh
    simpa using hh
  constructor
  · rw [Walk.isPath_def,Walk.support_append_eq_support_dropLast_append,List.nodup_append']
    have hnodup := hr.support_nodup
    rw [← r.dropLast_support_concat,List.nodup_append'] at hnodup
    exact ⟨hnodup.1,(s.isPath_reverse_iff.mpr hs).support_nodup,newDis⟩
  · intro he
    by_cases h : a' = x
    · exact hn ((har.mp h).trans (hbs.mp (he.symm.trans h)).symm)
    · exact newDis (drop_start r h) (he.symm ▸ s.reverse.end_mem_support)

set_option maxHeartbeats 500000 in
theorem make_recipe (t : Track G) (x : V) :
    Nonempty (Recipe t x) := by
  by_cases hx : x ∈ t.walk.support
  swap
  · exact off_path _ _ hx
  obtain ⟨p,r,hp,hr,he⟩ := t.simple.mem_support_iff_exists_append.mp hx
  let q := r.reverse
  have hq : q.IsPath := r.isPath_reverse_iff.mpr hr
  have hpath : t.walk = p.append q.reverse := by simpa [q] using he
  have hs : (p.append q.reverse).IsPath := hpath ▸ t.simple
  refine ⟨⟨hooks p ∪ hooks q,hook_inj hs,?_,?_,?_⟩⟩
  · intro j hj
    rw [hpath,Walk.edges_append,Walk.edges_reverse,List.mem_append,List.mem_reverse]
    exact (mem_union.mp hj).imp hook_edge hook_edge
  · intro v hv hv' _
    rcases (occ_pos _ _).mp hv' with ha|hb
    · exact ⟨_,mem_union_left _ (hook_iff.mpr ⟨ha ▸ hv,rfl⟩),ha⟩
    · exact ⟨_,mem_union_right _ (hook_iff.mpr ⟨hb ▸ hv,rfl⟩),hb⟩
  · intro U hu hA
    let I := U ∩ hooks p
    let J := U ∩ hooks q
    have hI : I ⊆ U := inter_subset_left
    have hJ : J ⊆ U := inter_subset_left
    have dis : Disjoint I J := (dis_hooks hs).mono inter_subset_right inter_subset_right
    have eq : U = I ∪ J := by
      ext j
      simp only [I,J,mem_union,mem_inter]
      exact ⟨fun h => (mem_union.mp (hu h)).imp (And.intro h) (And.intro h),
        fun h => h.elim And.left And.left⟩
    obtain ⟨a,u,hu',ha,h1,hv,he⟩ := flip hp I inter_subset_right
      (fun j hj => hA j (hI hj))
    obtain ⟨b,w,hw',hb,h2,hw,hf⟩ := flip hq J inter_subset_right
      (fun j hj => hA j (hJ hj))
    obtain ⟨huw,hne⟩ := pair_paths hs t.ne hu' ha h1 hw' hb h2
    let t' : Track G := ⟨_,_,_,huw,hne⟩
    refine ⟨t',fun h => (h hx).elim,?_,?_⟩
    · intro v
      simp only [occ,t',eq,Finset.sum_union dis]
      have := hv v
      have := hw v
      omega
    · intro e
      simp only [useEdge,t',eq,Finset.sum_union dis,hpath,Walk.edges_append,
        Walk.edges_reverse,List.count_append,List.count_reverse]
      have := he e
      have := hf e
      omega

end PrefixSelection.Exchange

end CyclePartitionProof
