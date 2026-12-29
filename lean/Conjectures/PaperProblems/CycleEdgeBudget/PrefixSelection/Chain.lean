import Mathlib

namespace CyclePartitionProof

/-!
# A finite chain of endpoint exchanges

The proof works for any set of arrows with pairwise distinct heads, even
when an arbitrary number of them leave a single vertex.
-/

open Finset SimpleGraph

namespace PrefixSelection.Exchange

variable {V : Type*} [DecidableEq V]

def Seen (H : Finset (V × V)) (y z : V) : Prop :=
  z = y ∨ ∃ j ∈ H, j.2 = z

omit [DecidableEq V] in
lemma Seen.extend {H U : Finset (V × V)} {y z : V} {j : V × V}
    (h : Seen U j.2 z) (hu : U ⊆ H) (hj : j ∈ H) : Seen H y z := by
  rcases h with he | ⟨k,hk,hk'⟩
  · exact Or.inr ⟨_,hj,he.symm⟩
  · exact Or.inr ⟨_,hu hk,hk'⟩

/-- An unoccupied head starts a chain. Its terminal vertex has no
outgoing arrow, and every additive statistic telescopes along the chain. -/
theorem chain (H : Finset (V × V)) (y : V)
    (inj : Set.InjOn (fun j : V × V => j.2) H) (miss : ∀ j ∈ H, j.2 ≠ y) :
    ∃ R ⊆ H, ∃ z, Seen H y z ∧ (∀ j ∈ H, j.1 ≠ z) ∧
      (∀ j ∈ R, Seen H y j.1) ∧
      ∀ f : V → ℕ, (∑ j ∈ R, f j.1) + f z = (∑ j ∈ R, f j.2) + f y := by
  induction H using Finset.strongInductionOn generalizing y with
  | _ H ih =>
    by_cases hs : ∃ j ∈ H, j.1 = y
    · obtain ⟨j,hj,rfl⟩ := hs
      have hsub := erase_subset j H
      have misses (k) (hk : k ∈ H.erase j) : k.2 ≠ j.2 :=
        fun he => (mem_erase.mp hk).1 (inj (hsub hk) hj he)
      obtain ⟨R,hr,z,hz,hend,hseen,hsum⟩ :=
        ih (H.erase j) (erase_ssubset hj) j.2 (inj.mono hsub) misses
      have hzj : j.1 ≠ z := by
        rcases hz with he|⟨k,hk,hk'⟩
        · exact fun h => miss _ hj (h.trans he).symm
        · exact fun h => miss _ (hsub hk) (hk'.trans h.symm)
      refine ⟨insert j R,insert_subset_iff.mpr ⟨hj,hr.trans hsub⟩,
        z,hz.extend hsub hj,?_,?_,?_⟩
      · intro k hk
        by_cases he : k = j
        · exact he ▸ hzj
        · exact hend _ (mem_erase.mpr ⟨he,hk⟩)
      · intro k hk
        rcases mem_insert.mp hk with rfl|hk
        · exact Or.inl rfl
        · exact (hseen _ hk).extend hsub hj
      · intro f
        have hnot : j ∉ R := fun h => notMem_erase _ _ (hr h)
        rw [sum_insert hnot,sum_insert hnot]
        have := hsum f
        omega
    · exact ⟨∅,empty_subset _,y,Or.inl rfl, fun j hj he => hs ⟨j,hj,he⟩,
        by simp,by simp⟩

def bit {α : Type*} [DecidableEq α] (a b : α) : ℕ := if a = b then 1 else 0

structure Track (G : SimpleGraph V) where
  a : V
  b : V
  walk : G.Walk a b
  simple : walk.IsPath
  ne : a ≠ b

variable {G : SimpleGraph V} {x z : V}

def occ (p : Track G) (v : V) : ℕ := bit p.a v + bit p.b v
def useEdge (p : Track G) (e : Sym2 V) : ℕ := p.walk.edges.count e

lemma count_iff (p : Track G) (e : Sym2 V) :
    useEdge p e = 1 ↔ e ∈ p.walk.edges := by
  constructor
  · intro h
    exact List.count_pos_iff.mp (show 0 < p.walk.edges.count e by
      change 0 < useEdge p e
      omega)
  · exact List.count_eq_one_of_mem p.simple.isTrail.edges_nodup

lemma used_pos (p : Track G) (e : Sym2 V) :
    0 < useEdge p e ↔ e ∈ p.walk.edges := List.count_pos_iff

lemma occ_pos (p : Track G) (v : V) :
    0 < occ p v ↔ p.a = v ∨ p.b = v := by
  unfold occ bit
  split_ifs <;> simp_all

omit [DecidableEq V] in
def single (hx : G.Adj x z) : Track G :=
  ⟨x,z,hx.toWalk, Walk.IsPath.of_adj hx,hx.ne⟩

lemma single_count (hx : G.Adj x z) (e : Sym2 V) : useEdge (single hx) e = bit s(x,z) e := by
  simp [useEdge,single,bit,List.count_cons]

omit [DecidableEq V] in
def rev (p : Track G) : Track G :=
  ⟨p.b,p.a,p.walk.reverse,p.walk.isPath_reverse_iff.mpr p.simple,p.ne.symm⟩

lemma occ_rev (p : Track G) (v : V) : occ (rev p) v = occ p v := by
  simp [occ,rev,add_comm]

lemma use_rev (p : Track G) (e : Sym2 V) : useEdge (rev p) e = useEdge p e := by
  simp [useEdge,rev]

theorem extend_end (p : Track G) (hx : G.Adj x z) (h : x ∉ p.walk.support)
    (hb : p.b = z) :
    ∃ q : Track G, (∀ v, occ q v + bit z v = occ p v + bit x v) ∧
      ∀ e, useEdge q e = useEdge p e + bit s(x,z) e := by
  subst z
  have hn : p.a ≠ x := fun he => h (he ▸ p.walk.start_mem_support)
  let q : Track G := ⟨_,_,p.walk.concat hx.symm, p.simple.concat h _,hn⟩
  refine ⟨q,?_,?_⟩
  · intro v
    simp only [q,occ]
    omega
  · intro e
    simp [useEdge,q,bit,List.count_cons,Sym2.eq_swap (a := p.b) (b := x)]

theorem extend (p : Track G) (hx : G.Adj x z) (h : x ∉ p.walk.support)
    (hz : 0 < occ p z) :
    ∃ q : Track G, (∀ v, occ q v + bit z v = occ p v + bit x v) ∧
      ∀ e, useEdge q e = useEdge p e + bit s(x,z) e := by
  rcases (occ_pos p z).mp hz with ha|hb
  · simpa only [occ_rev,use_rev] using
      (extend_end (rev p) hx (by simpa [rev] using h) ha)
  · exact extend_end p hx h hb

/-- Local record of the arrows at x and the effect of reversing any
subfamily of those arms. The whole record is empty away from x. -/
structure Recipe (p : Track G) (x : V) where
  rows : Finset (V × V)
  inject : Set.InjOn (fun j : V × V => j.2) rows
  in_path : ∀ j ∈ rows, s(x,j.2) ∈ p.walk.edges
  cover : ∀ v, v ≠ x → 0 < occ p v → x ∈ p.walk.support → ∃ j ∈ rows, j.1 = v
  action : ∀ U ⊆ rows, (∀ j ∈ U, G.Adj x j.1) →
    ∃ q : Track G, (x ∉ p.walk.support → q = p) ∧
      (∀ v, occ q v + (∑ j ∈ U, bit j.1 v) = occ p v + (∑ j ∈ U, bit j.2 v)) ∧
      ∀ e, useEdge q e + (∑ j ∈ U, bit s(x,j.2) e) =
        useEdge p e + (∑ j ∈ U, bit s(x,j.1) e)

theorem off_path (p : Track G) (x : V) (h : x ∉ p.walk.support) :
    Nonempty (Recipe p x) := by
  refine ⟨⟨∅,by simp,by simp,fun _ _ _ hx => (h hx).elim,?_⟩⟩
  intro U hu _
  rw [subset_empty.mp hu]
  exact ⟨p,by simp⟩

end PrefixSelection.Exchange

end CyclePartitionProof
