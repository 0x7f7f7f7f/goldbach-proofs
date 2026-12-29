import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Routing
import Conjectures.PaperProblems.CycleEdgeBudget.PrefixSelection.Sampling

namespace CyclePartitionProof

/-!
# Simultaneous sampled routing and spare-edge control

Combine the sample quotas and greedy routing bounds before the partition
into paths.
-/

open Finset SimpleGraph

namespace PrefixSelection.Routing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {B : Finset V} {k : ℕ} {f g : V → V}

def load (S : Finset V) (f g : V → V) (v : V) : ℕ :=
  (S.filter (fun x => f x = v)).card + (S.filter (fun x => g x = v)).card

theorem total_load (S : Finset V) (f g : V → V) :
    ∑ v, load S f g v = 2*S.card := by
  have hs (a : V → V) : (∑ v, (S.filter (fun x => a x = v)).card) = S.card := by
    simp only [card_filter]
    rw [Finset.sum_comm]
    simp
  simp [load,Finset.sum_add_distrib,hs,two_mul]

omit [Fintype V] in
theorem load_insert {S : Finset V} {x : V} (hx : x ∉ S) (a b : V) (v : V) :
    load (insert x S) (Function.update f x a) (Function.update g x b) v =
      load S f g v + (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
  have aux (u : V → V) (y : V) :
      ((insert x S).filter (fun t => Function.update u x y t = v)).card =
      (S.filter fun t => u t = v).card + (if y = v then 1 else 0) := by
    have e : S.filter (fun t => Function.update u x y t = v) =
        S.filter (fun t => u t = v) := by
      apply filter_congr
      intro t ht
      rw [Function.update_of_ne (show t ≠ x from fun h => hx (h ▸ ht))]
    rw [filter_insert,e,Function.update_self]
    split <;> simp [hx]
  rw [load,aux,aux,load]
  omega

/-- The two choices at every row are distinct and share one capacity budget. -/
theorem pair_assignment (R : V → Finset V) (S : Finset V)
    (room : ∀ x ∈ S, 2*S.card + k < (R x).card*k) :
    ∃ f g : V → V, (∀ x ∈ S, f x ∈ R x ∧ g x ∈ R x ∧ f x ≠ g x) ∧
      ∀ v, load S f g v ≤ k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨id,id,by simp [load]⟩
  | @insert x S hx ih =>
    have hs := card_insert_of_notMem hx
    obtain ⟨f,g,hmem,hload⟩ := ih (fun v hv => by
      have := room v (mem_insert_of_mem hv)
      omega)
    let C := univ.filter fun v => k ≤ load S f g v
    have hC : C.card*k ≤ 2*S.card := by
      calc
        _ = ∑ _ ∈ C, k := by simp
        _ ≤ ∑ v ∈ C, load S f g v := sum_le_sum fun _ hv => (mem_filter.mp hv).2
        _ ≤ ∑ v, load S f g v :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ = _ := total_load _ _ _
    have ht : 1 < (R x \ C).card := by
      by_contra! hle
      have hsmall : (R x).card ≤ C.card + 1 := by
        have := le_card_sdiff C (R x)
        omega
      have hb := Nat.mul_le_mul_right k hsmall
      rw [Nat.add_mul,one_mul] at hb
      have := room x (mem_insert_self x S)
      omega
    obtain ⟨a,ha,b,hb,hne⟩ := one_lt_card.mp ht
    obtain ⟨ha',ha''⟩ := mem_sdiff.mp ha
    obtain ⟨hb',hb''⟩ := mem_sdiff.mp hb
    refine ⟨Function.update f x a,Function.update g x b,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · simpa using And.intro ha' (And.intro hb' hne)
      · have hn : y ≠ x := fun h => hx (h ▸ hy)
        simpa [Function.update_of_ne hn] using hmem y hy
    · intro v
      rw [load_insert hx]
      have : k ≤ load S f g a → False := fun h => ha'' (mem_filter.mpr ⟨mem_univ _,h⟩)
      have : k ≤ load S f g b → False := fun h => hb'' (mem_filter.mpr ⟨mem_univ _,h⟩)
      have := hload v
      split_ifs <;> grind

structure Marks (G : SimpleGraph V) (B : Finset V) (k : ℕ) (f g : V → V) : Prop where
  choices : ∀ x ∉ B, (f x ∈ B ∧ G.Adj x (f x)) ∧
    (g x ∈ B ∧ G.Adj x (g x)) ∧ f x ≠ g x
  budget : ∀ v, load (univ \ B) f g v ≤ k

def marked (B : Finset V) (f g : V → V) : Finset (Sym2 V) :=
  (univ \ B).biUnion fun x => {s(x,f x),s(x,g x)}

theorem Marks.degree (M : Marks G B k f g) (hk : 2 ≤ k) (v : V) :
    (adjacentIn (marked B f g) v).card ≤ k := by
  by_cases hv : v ∈ B
  · let S := univ \ B
    have sub : adjacentIn (marked B f g) v ⊆
        S.filter (fun x => f x = v) ∪ S.filter (fun x => g x = v) := by
      intro w hw
      obtain ⟨x,hx,he⟩ := mem_biUnion.mp (mem_adjacentIn.mp hw)
      have hnv : v ≠ x := fun h => (mem_sdiff.mp hx).2 (h ▸ hv)
      simp only [mem_insert,mem_singleton,Sym2.eq_iff,hnv,false_and,false_or] at he
      rcases he with ⟨he,rfl⟩ | ⟨he,rfl⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,he.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,he.symm⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (M.budget v))
  · have sub : adjacentIn (marked B f g) v ⊆ {f v,g v} := by
      intro w hw
      obtain ⟨x,hx,he⟩ := mem_biUnion.mp (mem_adjacentIn.mp hw)
      obtain ⟨hf,hg,_⟩ := M.choices x (mem_sdiff.mp hx).2
      have hf' : v ≠ f x := fun h => hv (h.symm ▸ hf.1)
      have hg' : v ≠ g x := fun h => hv (h.symm ▸ hg.1)
      simp only [mem_insert,mem_singleton,Sym2.eq_iff,hf',hg',false_and,or_false] at he
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    exact (card_le_card sub).trans (card_le_two.trans hk)

namespace Growth

open PrefixSelection.Sampling

noncomputable section

variable [DecidableRel G.Adj] {h : ℝ} {N : ℕ}

def quota (r h : ℝ) (N : ℕ) := threshold r h / (2*N)

set_option maxHeartbeats 350000 in
theorem Expands.reservoirs (E : Expands G h) (hn : 2 ≤ Fintype.card V)
    (hh : 0 < h) (hr : h ≤ size V) (hN : 3 ≤ N)
    (hd : 16*Real.log (2*size V) ≤ quota (size V) h N) :
    ∃ Z : Fin 3 → Finset V, Pairwise (fun i j => Disjoint (Z i) (Z j)) ∧
      ∀ i, ((Z i).card:ℝ) ≤ 2*(size V / N) ∧
        (∀ v, h/(2*N) ≤ ((Z i ∩ G.neighborFinset v).card:ℝ)) ∧
        Nonempty (Supply G (Z i) ⌊quota (size V) h N⌋₊ ⌊width (size V) h⌋₊) := by
  obtain ⟨A,hA,build⟩ := E.frame hn hh hr
  have hn' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have row (v : V) : h/(2*N) ≤ mean (G.neighborFinset v) N/2 := by
    rw [mean,G.card_neighborFinset_eq_degree]
    field_simp
    exact E.degree hn v
  have hth : threshold (size V) h ≤ h := by
    have hp := hh.trans_le hr
    unfold threshold
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hr hh.le]
  have hq : quota (size V) h N ≤ h/(2*N) :=
    div_le_div_of_nonneg_right hth (by positivity)
  have rows (v : V) : 2*quota (size V) h N ≤ mean (G.neighborFinset v) N := by
    linarith [row v]
  have ranks (x v : V) : 2*quota (size V) h N ≤ mean (A x v) N := by
    unfold mean quota
    field_simp
    linarith [hA x v]
  obtain ⟨Z,sep,good⟩ := sample_rows (V := V) (d := quota (size V) h N) hN
    (by omega) (fun v => G.neighborFinset v) A rows ranks hd
  have pos : 0 ≤ quota (size V) h N := by unfold quota threshold size; positivity
  refine ⟨Z,sep,fun i => ⟨?_,?_,build (Z i) _ ?_ ?_⟩⟩
  · simpa [mean,size] using (good i).1
  · intro v
    rw [inter_comm]
    exact (row v).trans ((good i).2.1 v)
  · intro v
    rw [inter_comm]
    exact Nat.cast_le (α := ℝ) |>.mp (((Nat.floor_le pos).trans hq).trans
      ((row v).trans ((good i).2.1 v)))
  · intro x v
    rw [inter_comm]
    exact Nat.cast_le (α := ℝ) |>.mp ((Nat.floor_le pos).trans ((good i).2.2 x v))

theorem marks_of_large (hN : 0 < N) (hk : 2 ≤ k)
    (hsize : 4 ≤ h/(2*N)) (hcap : 8*size V*N ≤ (k:ℝ)*h)
    (row : ∀ v, h/(2*N) ≤ ((B ∩ G.neighborFinset v).card:ℝ)) :
    ∃ f g : V → V, Marks G B k f g := by
  let R (v : V) := B ∩ G.neighborFinset v
  have room (v : V) (_ : v ∈ univ \ B) :
      2*(univ \ B).card + k < (R v).card*k := by
    have hb : (2:ℝ)*((univ \ B).card:ℝ) ≤ 2*size V :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) (by norm_num)
    have hn' : (0:ℝ) < N := by exact_mod_cast hN
    have h1 : 4*size V ≤ h/(2*N)*k := by
      field_simp
      nlinarith
    have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have h2 : 2*(univ \ B).card + (k:ℝ) < ((R v).card:ℝ)*k := by
      unfold R
      nlinarith [mul_le_mul_of_nonneg_right (row v) hp.le,
        mul_le_mul_of_nonneg_right hsize hp.le]
    exact_mod_cast h2
  obtain ⟨f,g,hfg,hb⟩ := pair_assignment R (univ \ B) room
  refine ⟨f,g,?_,hb⟩
  intro x hx
  simpa [R] using hfg x (mem_sdiff.mpr ⟨mem_univ _,hx⟩)

end
end Growth
end PrefixSelection.Routing

end CyclePartitionProof
