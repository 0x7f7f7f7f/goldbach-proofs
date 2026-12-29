import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Geometry
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Crash
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Enum
import Conjectures.FiveFlow.ElevenCutCanonicalBalance.Room

-- Four-shore argument from the public FiveFlow eleven-cut route.
open Finset CanonicalFlowPartitionSwitchingAux
open scoped Classical
namespace FourShore
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (t h : E → V) (c : E → Fin 4) (Z : Finset V)


variable {t h : E → V} {c : E → Fin 4} {Z : Finset V} {m : M → V} {s : C → Finset V}
  {F : M → Finset V} {D : C → Finset M}

omit [DecidableEq E] in
private theorem switch_one (W : Config t h c Z m s)
    {i j : C} {z w : M} (ij : i ≠ j)
    (two : (group i j w).card = 2)
    (ha : sig z i ≠ sig w i) (hb : sig z j = sig w j) :
    (group i j z).card = 1 ∧
    diag t h s i j z = bridge t h (wing s i j w) (wing s j i w) := by
  have ea : side s i z = univ \ side s i w := by
    ext
    simp only [mem_sdiff, mem_univ, true_and, side_mem]
    cases h1 : sig z i <;> cases h2 : sig w i <;> simp_all
  have eb : side s j z = side s j w := by simp [side, hb]
  have f : cell s i j z = wing s i j w := by
    unfold cell wing
    rw [ea,eb]
    ext
    simp [and_comm]
  have g : other s i j z = wing s j i w := by
    unfold other wing
    rw [ea,eb]
    ext
    simp [not_or]
  rw [← cell_count W, f, wing_count W]
  have q := (sizes i j ij w).2.1
  refine ⟨by omega, ?_⟩
  unfold diag
  rw [f,g]

omit [DecidableEq E] in
lemma dia_cases (W : Config t h c Z m s)
    {i j : C} {z w : M} (ij : i ≠ j)
    (two : (group i j w).card = 2) :
    ((group i j z).card = 2 ∧ diag t h s i j z = diag t h s i j w) ∨
    ((group i j z).card = 1 ∧
      diag t h s i j z = bridge t h (wing s i j w) (wing s j i w)) := by
  by_cases a : sig z i = sig w i
  · by_cases b : sig z j = sig w j
    · left
      have hq : z ∈ group i j w := by simp [group,a,b]
      obtain ⟨e1,e2,e3⟩ := same_cell (s := s) hq
      simp only [e3,two,diag,e1,e2,and_self]
    · right
      rw [sw_group, br_swap]
      have h2 := switch_one W (Ne.symm ij) (by rwa [sw_group j i]) b a
      rw [diag,cell_swap,other_swap]
      exact h2
  · by_cases b : sig z j = sig w j
    · exact Or.inr (switch_one W ij two a b)
    · left
      have hq : z ∈ anti i j w := mem_filter.mpr ⟨mem_univ _,a,b⟩
      obtain ⟨e1,e2⟩ := diff_cell (s := s) hq
      rw [←cell_count W, e1, other_count W, ← (sizes i j ij w).1, two]
      unfold diag
      rw [e1,e2,br_swap]
      exact ⟨rfl,rfl⟩

omit [DecidableEq E] in
lemma guard_bound (W : Config t h c Z m s) {f : C → C → M} (hf : Choice D f)
    (no : ∀ i j, i ≠ j → good D i j (f i j) → (diag t h s i j (f i j)).card = 0)
    (one : ∀ i j, i ≠ j → ¬ elig D i j (anti i j (f i j)) →
      (bridge t h (wing s i j (f i j)) (wing s j i (f i j))).card ≤ 1)
    {i j : C} {z : M} (ij : i ≠ j)
    (p : guardPair D f i j z) :
    (diag t h s i j z).card ≤ rate i j z := by
  unfold rate
  rcases dia_cases W (z := z) ij (hf.double i j ij) with ⟨he,hg⟩|⟨he,hg⟩
  · rw [hg,no i j ij (p.resolve_right (fun l => by omega)).2]
    exact Nat.zero_le _
  · rw [hg,ite_eq_right (by omega)]
    exact one i j ij (p.resolve_left (fun l => by omega)).2

theorem finish (G : World t h c Z m s F D) {f : C → C → M} (hf : Choice D f)
    (sm : ∀ i j, i ≠ j → (cell s i j (f i j)).card ≤ 8)
    (no : ∀ i j, i ≠ j → good D i j (f i j) → (diag t h s i j (f i j)).card = 0)
    (one : ∀ i j, i ≠ j → ¬ elig D i j (anti i j (f i j)) →
      (bridge t h (wing s i j (f i j)) (wing s j i (f i j))).card ≤ 1) : False := by
  obtain ⟨z,a,b,i,j,ab,ij,ai,aj,bi,bj,za,zi,ga,gi,p1,p2,p3,p4⟩ := enumeration D G.ds f hf
  have prep (u v : C) (ne : u ≠ v) (hz : z ∈ group u v (f u v))
      (g : good D u v (f u v)) :
      (group u v z).card = 2 ∧ (cell s u v z).card ≤ 8 ∧
      9 ≤ (univ \ cell s u v z).card ∧ (diag t h s u v z).card = 0 := by
    obtain ⟨e1,e2,e3⟩ := same_cell (s := s) hz
    rw [e3, hf.double _ _ ne, e1]
    refine ⟨rfl, sm _ _ ne, ?_, ?_⟩
    · exact offshore t h c Z G.H G.W (rc_cap _ _ _ (side_rc G.W _ _) (side_rc G.W _ _))
        (by rw [cell_count G.W, hf.double u v ne])
    · unfold diag
      rw [e1,e2]
      exact no u v ne g
  obtain ⟨ua,qa,xa,da⟩ := prep a b ab za ga
  obtain ⟨ui,qi,xi,di⟩ := prep i j ij zi gi
  exact crash t h c Z G.H G.W ab ij ai aj bi bj ua ui qa qi xa xi da di
    (guard_bound G.W hf no one ai p1) (guard_bound G.W hf no one aj p2)
    (guard_bound G.W hf no one bi p3) (guard_bound G.W hf no one bj p4)

end FourShore
