import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Closure

namespace CyclePartitionProof

/-!
# Expanding a simple quotient cycle into one simple cycle

Replace each vertex on the cycle by a simple path, possibly of length
zero. The connecting edges are the unique representatives in the retained
edge set. The conclusion identifies the resulting undirected edge set exactly.
-/

open SimpleGraph Finset

namespace PrefixSelection.Lift

open PrefixSelection.Routing

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V}
  {H : SimpleGraph W} {x y : W}

structure Block (G : SimpleGraph V) where
  entry : V
  exit : V
  path : G.Walk entry exit
  simple : path.IsPath

def spine (a b : W → V) : List W → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | i :: j :: L => insert s(a i,b j) (spine a b (j :: L))

def body (B : W → Block G) (L : List W) :=
  L.toFinset.biUnion fun i => used (B i).path

def joined (B : W → Block G) (i j : W) := G.Adj (B i).exit (B j).entry
def apart (B : W → Block G) (i j : W) :=
  (B i).path.support.Disjoint (B j).path.support

omit [DecidableEq W] in
lemma spine_close (a b : W → V) (i k : W) (L : List W) :
    spine a b ((i :: L) ++ [k]) =
      insert s(a ((i :: L).getLast (by simp)),b k) (spine a b (i :: L)) := by
  induction L generalizing i with
  | nil => simp [spine]
  | cons j L ih =>
    simp only [List.cons_append,List.getLast_cons_cons,spine]
    rw [show j :: (L ++ [k]) = (j :: L) ++ [k] by rfl,ih j,insert_comm]

theorem build (B : W → Block G) (i : W) (L : List W)
    (hc : (i :: L).IsChain (joined B)) (hd : (i :: L).Pairwise (apart B)) :
    ∃ p : G.Walk (B i).entry (B ((i :: L).getLast (by simp))).exit,
      p.IsPath ∧ L.length ≤ p.length ∧
      (∀ v ∈ p.support, ∃ j ∈ i :: L, v ∈ (B j).path.support) ∧
      used p = spine (fun j => (B j).exit) (fun j => (B j).entry) (i :: L) ∪
        body B (i :: L) := by
  induction L generalizing i with
  | nil =>
    refine ⟨(B i).path,(B i).simple,by simp,?_,?_⟩
    · intro v hv
      exact ⟨i,by simp,hv⟩
    · simp [spine,body]
  | cons j L ih =>
    obtain ⟨hij,hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨hi,hd⟩ := List.pairwise_cons.mp hd
    obtain ⟨p,hp,hl,hs,he⟩ := ih j hc hd
    have dis : (B i).path.support.Disjoint p.support := by
      intro v hv hw
      obtain ⟨k,hk,hv'⟩ := hs v hw
      exact hi k hk hv hv'
    rw [List.getLast_cons_cons]
    change G.Adj (B i).exit (B j).entry at hij
    let walk := (B i).path.append (Walk.cons hij p)
    refine ⟨walk,?_,?_,?_,?_⟩
    · rw [Walk.isPath_def]
      simp only [walk,Walk.support_append,Walk.support_cons,List.tail_cons,List.nodup_append']
      exact ⟨(B i).simple.support_nodup,hp.support_nodup,dis⟩
    · simp only [walk,Walk.length_append,Walk.length_cons,List.length_cons]
      omega
    · intro v hv
      simp only [walk,Walk.support_append,Walk.support_cons,List.tail_cons,List.mem_append] at hv
      rcases hv with h|h
      · exact ⟨i,by simp,h⟩
      obtain ⟨k,hk,hv'⟩ := hs v h
      exact ⟨k,List.mem_cons_of_mem _ hk,hv'⟩
    · have eq : body B (i :: j :: L) = used (B i).path ∪ body B (j :: L) := by
        ext e
        simp [body]
      rw [spine,eq]
      ext e
      have hh := Finset.ext_iff.mp he e
      simp only [mem_used,mem_union] at hh
      simp only [walk,mem_used,Walk.edges_append,Walk.edges_cons,List.mem_append,
        List.mem_cons,hh,mem_union,mem_insert]
      tauto

theorem close (B : W → Block G) (i : W) (L : List W) (hl : 2 ≤ L.length)
    (hc : ((i :: L) ++ [i]).IsChain (joined B))
    (hd : (i :: L).Pairwise (apart B)) :
    Cycle G (spine (fun j => (B j).exit) (fun j => (B j).entry) ((i :: L) ++ [i]) ∪
      body B (i :: L)) := by
  obtain ⟨p,hp,len,_,he⟩ := build B i L hc.left_of_append hd
  have back : G.Adj (B ((i :: L).getLast (by simp))).exit (B i).entry :=
    hc.rel_getLast_head_of_append (by simp) (by simp)
  refine ⟨_,Walk.cons back p,(p.cons_isCycle_iff back).mpr ⟨hp,?_⟩,?_⟩
  · intro h
    have := hp.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ h)
    omega
  · rw [spine_close]
    have eq : used (Walk.cons back p) =
        insert s((B ((i :: L).getLast (by simp))).exit,(B i).entry) (used p) := by
      ext; simp
    rw [eq,he,insert_union]

omit [DecidableEq V] in
lemma spine_edges {u v : W} (p : H.Walk u v) : spine id id p.support = used p := by
  induction p with
  | nil => simp [spine,used]
  | @cons a b c ha p ih =>
    rw [Walk.support_cons,← p.cons_tail_support,spine,p.cons_tail_support,ih]
    ext
    simp

def HasRep (B : W → Block G) (π : V → W) (R : Finset (Sym2 V)) (a b : W) :=
  s((B a).exit,(B b).entry) ∈ R ∧ Sym2.map π s((B a).exit,(B b).entry) = s(a,b)

omit [DecidableEq W] [DecidableEq V] in
lemma rep_join {B : W → Block G} {π : V → W} {R : Finset (Sym2 V)}
    (hR : ∀ e ∈ R, e ∈ G.edgeSet) {i j : W} (h : HasRep B π R i j) : joined B i j :=
  hR _ h.1

lemma spine_reps {B : W → Block G} {π : V → W} {R : Finset (Sym2 V)}
    (inj : Set.InjOn (Sym2.map π) R) (L : List W) (h : L.IsChain (HasRep B π R)) :
    spine (fun j => (B j).exit) (fun j => (B j).entry) L =
      R.filter (fun e => Sym2.map π e ∈ spine id id L) := by
  induction L with
  | nil => simp [spine]
  | cons i L ih =>
    cases L with
    | nil => simp [spine]
    | cons j L =>
      obtain ⟨hij,h⟩ := List.isChain_cons_cons.mp h
      rw [spine,ih h,spine]
      ext e
      simp only [mem_insert,mem_filter,id_eq]
      constructor
      · rintro (rfl|⟨hr,he⟩)
        · exact ⟨hij.1,Or.inl hij.2⟩
        · exact ⟨hr,Or.inr he⟩
      · rintro ⟨hr,he|he⟩
        · exact Or.inl (inj hr hij.1 (he.trans hij.2.symm))
        · exact Or.inr ⟨hr,he⟩

theorem lift {u : W} {p : H.Walk u u} (hp : p.IsCycle) (B : W → Block G)
    {π : V → W} {R : Finset (Sym2 V)} (hR : ∀ e ∈ R, e ∈ G.edgeSet)
    (inj : Set.InjOn (Sym2.map π) R) (hr : p.support.IsChain (HasRep B π R))
    (sep : ∀ i ∈ p.support, ∀ j ∈ p.support, i ≠ j → apart B i j) :
    Cycle G (R.filter (fun e => Sym2.map π e ∈ used p) ∪ body B p.support) := by
  have hd : p.support.dropLast.Pairwise (apart B) := by
    apply hp.nodup_dropLast_support.imp_of_mem
    intro i j hi hj hij
    exact sep i (List.mem_of_mem_dropLast hi) j (List.mem_of_mem_dropLast hj) hij
  have hlen : 3 ≤ p.support.dropLast.length := by
    simpa using hp.three_le_length
  have chain : p.support.IsChain (joined B) := hr.imp (fun _ _ h => rep_join hR h)
  have eq := p.dropLast_support_concat
  generalize he : p.support.dropLast = L at hd hlen eq
  cases L with
  | nil => simp at hlen
  | cons i L =>
    have hi : i = u := by
      have := congrArg List.head? eq
      rw [← p.cons_tail_support] at this
      exact Option.some.inj this
    subst i
    have hc := close B u L (by simp at hlen; omega) (eq.symm ▸ chain) hd
    have hb : body B (u :: L) = body B p.support := by
      rw [← eq]
      ext
      simp [body]
    rw [hb,eq,spine_reps inj _ hr,spine_edges] at hc
    exact hc

end PrefixSelection.Lift

end CyclePartitionProof
