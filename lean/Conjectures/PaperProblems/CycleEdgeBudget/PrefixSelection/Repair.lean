import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Flow

namespace CyclePartitionProof

/-!
# Protecting one vertex in a partition into paths

The total endpoint budget is two per vertex and one at the protected
vertex. Deleting a single edge shifts the protection to its opposite
endpoint. The chain exchange then restores the original edge set.
-/

open Finset SimpleGraph

namespace PrefixSelection.Exchange

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {m : ℕ} {P : Fin m → Track G} {E : Finset (Sym2 V)} {x y : V}

omit [DecidableEq V] in
lemma sum_update (Q : Fin m → Track G) (i : Fin m) (t : Track G)
    (f : Track G → ℕ) :
    (∑ l, f (Function.update Q i t l)) + f (Q i) = (∑ l, f (Q l)) + f t := by
  rw [← add_sum_erase _ (fun l => f (Function.update Q i t l)) (mem_univ i),
    ← add_sum_erase _ (fun l => f (Q l)) (mem_univ i), Function.update_self]
  have h : (∑ l ∈ univ.erase i, f (Function.update Q i t l)) =
      ∑ l ∈ univ.erase i, f (Q l) := by
    exact Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1]
  rw [h]
  omega

lemma part_insert (h : Part E P) (hfree : s(x,y) ∉ E)
    {n : ℕ} {T : Fin n → Track G}
    (hc : ∀ e, counts T e = counts P e + bit s(x,y) e) : Part (insert s(x,y) E) T := by
  intro e
  rw [hc,h]
  by_cases he : e = s(x,y)
  · simp [he,hfree,bit]
  · simp [he,Ne.symm he,bit]

theorem repair (h : Part E P) (hxy : G.Adj x y) (hfree : s(x,y) ∉ E)
    (hx : degree P x ≤ 1) (hb : ∀ v, degree P v ≤ 2) :
    ∃ (n : ℕ) (T : Fin n → Track G), Part (insert s(x,y) E) T ∧
      degree T y ≤ 1 ∧ ∀ v, degree T v ≤ 2 := by
  obtain ⟨z,Q,hxz,hocc,hedge,havail⟩ := flow h hxy hfree
  by_cases hz : ∃ i, 0 < occ (P i) z
  · obtain ⟨i,hi⟩ := hz
    obtain ⟨t,ht,he⟩ := extend (Q i) hxz (havail i hi).1 (havail i hi).2
    let T := Function.update Q i t
    have hnew (v) : degree T v + bit y v = degree P v + bit x v := by
      have hh := sum_update Q i t (fun p => occ p v)
      have h1 := hocc v
      have := ht v
      unfold degree at h1 ⊢
      unfold T
      omega
    refine ⟨m,T,part_insert h hfree ?_,?_,?_⟩
    · intro e
      have hh := sum_update Q i t (fun p => useEdge p e)
      have h1 := hedge e
      have := he e
      unfold counts at h1 ⊢
      unfold T
      omega
    · have h1 := hnew y
      simp [bit,hxy.ne] at h1
      have := hb y
      omega
    · intro v
      have h1 := hnew v
      by_cases he : x = v
      · subst v
        simp [bit] at h1
        omega
      · have := hb v
        simp [bit,he] at h1
        omega
  · let T : Fin (m+1) → Track G := Fin.cons (single hxz) Q
    have hzero : degree P z = 0 := sum_eq_zero fun i _ =>
      Nat.eq_zero_of_not_pos (fun hi => hz ⟨i,hi⟩)
    have hnew (v) : degree T v + bit y v = degree P v + bit x v + 2*bit z v := by
      have h1 := hocc v
      have heq : degree T v = bit x v + bit z v + degree Q v := by
        rw [degree, Fin.sum_univ_succ]
        simp [T, single, occ, degree]
      omega
    refine ⟨_,T,part_insert h hfree ?_,?_,?_⟩
    · intro e
      rw [counts,Fin.sum_univ_succ]
      simpa [T,single_count,counts,add_comm] using hedge e
    · have h1 := hnew y
      by_cases he : z = y
      · subst z
        simp [bit,hxy.ne] at h1
        omega
      · simp [bit,hxy.ne,he] at h1
        have := hb y
        omega
    · intro v
      have h1 := hnew v
      by_cases he : z = v
      · subst v
        simp [bit,hxz.ne] at h1
        omega
      · by_cases he' : x = v
        · subst v
          simp [bit,he] at h1
          omega
        · simp [bit,he,he'] at h1
          have := hb v
          omega

lemma isolated (h : Part E P) (p : V) (hp : ∀ v, s(v,p) ∉ E) : degree P p = 0 := by
  apply sum_eq_zero
  intro i _
  by_contra! hn
  have hpos := (occ_pos (P i) p).mp (Nat.pos_of_ne_zero hn)
  have hmem : p ∈ (P i).walk.support := by
    rcases hpos with rfl|rfl
    · exact (P i).walk.start_mem_support
    · exact (P i).walk.end_mem_support
  obtain ⟨e,he,hv⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (Walk.not_nil_of_ne (P i).ne)).mp hmem
  have hE := h.mem he
  induction e using Sym2.ind with
  | _ v w =>
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact hp w (Sym2.eq_swap ▸ hE)
    · exact hp v hE

theorem protect (G : SimpleGraph V) (E : Finset (Sym2 V))
    (sub : ∀ e ∈ E, e ∈ G.edgeSet) (p : V) :
    ∃ (n : ℕ) (P : Fin n → Track G), Part E P ∧ degree P p ≤ 1 ∧
      ∀ v, degree P v ≤ 2 := by
  induction E using Finset.strongInductionOn generalizing p with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with rfl|⟨e,he⟩
    · exact ⟨0,Fin.elim0,by simp [Part,degree,counts]⟩
    have choice : ∃ x y, s(x,y) ∈ E ∧ (y = p ∨ ∀ v, s(v,p) ∉ E) := by
      by_cases h : ∃ x, s(x,p) ∈ E
      · obtain ⟨x,hx⟩ := h
        exact ⟨x,p,hx,Or.inl rfl⟩
      · induction e using Sym2.ind with
        | _ a b => exact ⟨a,b,he,Or.inr (not_exists.mp h)⟩
    obtain ⟨x,y,hxy,hp⟩ := choice
    have hadj : G.Adj x y := sub _ hxy
    obtain ⟨m,P,h,hx,hb⟩ := ih (E.erase s(x,y)) (erase_ssubset hxy)
      (fun a ha => sub _ ((erase_subset _ _) ha)) x
    obtain ⟨n,T,ht,hy,hb'⟩ := repair h hadj (notMem_erase _ _) hx hb
    rw [insert_erase hxy] at ht
    refine ⟨n,T,ht,?_,hb'⟩
    rcases hp with rfl|ho
    · exact hy
    rw [isolated ht p ho]
    omega

end PrefixSelection.Exchange

end CyclePartitionProof
