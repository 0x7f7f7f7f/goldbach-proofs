import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Convergence
import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Thin

/-
SPDX-License-Identifier: Apache-2.0
Record separation of countably many pairs of rational test functions. One
compact set per ordered pair suffices, regardless of the size of a layer.
-/

namespace M0356
open Set Topology Filter PiNat
open Ishiki.M1M3.CompactOpenPairTests

structure Layer (A : Palette) where
  sets : Set (Set A.space)
  clopen : ∀ V ∈ sets, IsClopen V
  closed : ∀ F ⊆ sets, IsClosed (⋃₀ F)

variable {A : Palette}

theorem layers_of_basis (h : CPBasis A.space IsClopen) :
    ∃ B : ℕ → Layer A, ∀ p : Pt, ∃ n V, V ∈ (B n).sets ∧ Step.start.element A ∈ V ∧
      ∀ f ∈ V, f.val p < 1 := by
  obtain ⟨B,base,cp,cl⟩ := h
  have closed (n : ℕ) (F : Set (Set A.space)) (sub : F ⊆ B n) : IsClosed (⋃₀ F) := by
    apply closure_eq_iff_isClosed.mp
    rw [cp n F sub]
    ext x
    simp only [mem_iUnion,mem_sUnion]
    constructor
    · rintro ⟨U,hu,hx⟩
      rw [(cl n U (sub hu)).isClosed.closure_eq] at hx
      exact ⟨U,hu,hx⟩
    · rintro ⟨U,hu,hx⟩
      exact ⟨U,hu,subset_closure hx⟩
  refine ⟨fun n => ⟨B n,cl n,closed n⟩,fun p => ?_⟩
  let O := {f : A.space | f.val p < 1}
  have op : IsOpen O :=
    isOpen_lt ((continuous_eval_const p).comp continuous_subtype_val) continuous_const
  have hz : Step.start.element A ∈ O := by
    change Step.start.val p < 1
    rw [Step.start_val]
    exact zero_lt_one
  obtain ⟨V,hV,zv,sub⟩ := base.exists_subset_of_mem_open hz op
  obtain ⟨n,hn⟩ := mem_iUnion.mp hV
  exact ⟨n,V,hn,zv,fun _ hf => sub hf⟩

namespace Layer

variable (B : Layer A)

def loss (u v : Step) : Prop := ∃ V ∈ B.sets, u.element A ∈ V ∧ v.element A ∉ V

private theorem witness (u v : Step) :
    ∃ K : Set Pt, IsCompact K ∧ (B.loss u v →
      ∃ V ∈ B.sets, u.element A ∈ V ∧
        ∀ f : A.space, (∀ y ∈ K, f.val y = v.val y) → f ∉ V) := by
  by_cases h : B.loss u v
  · obtain ⟨V,hV,hu,hv⟩ := h
    obtain ⟨D,od,eq⟩ := isOpen_induced_iff.mp (B.clopen V hV).isClosed.isOpen_compl
    have inD : (v.element A).val ∈ D := show v.element A ∈ Subtype.val ⁻¹' D by
      rw [eq]; exact hv
    obtain ⟨⟨K,n⟩,⟨ck,_⟩,sub⟩ :=
      (neighborhood_basis _).mem_iff.mp (od.mem_nhds inD)
    refine ⟨K,ck,fun _ => ⟨V,hV,hu,?_⟩⟩
    intro f same
    change f ∈ Vᶜ
    rw [← eq]
    apply sub
    intro y hy
    change dist (f.val y) (v.val y) < (1/2 : ℝ)^n
    rw [same _ hy,dist_self]
    positivity
  · exact ⟨∅,isCompact_empty,fun hv => (h hv).elim⟩

noncomputable def test (u v : Step) : Set Pt := (B.witness u v).choose

theorem compact_test (u v : Step) : IsCompact (B.test u v) := (B.witness u v).choose_spec.1

noncomputable def excluded : Set Pt := ⋃ u : Step, ⋃ v : Step, B.test u v

theorem thin_excluded : Thin B.excluded :=
  thin_iUnion fun u => thin_all_compacts (B.test u) (B.compact_test u)

def link (p : Pt) (u v : Step) (a b : ℕ) : Prop :=
  a < b ∧ Lift p a u v ∧ B.loss u v ∧ Disjoint (B.test u v) (cylinder p b)

def chain (p : Pt) (u : ℕ → Step) (m : ℕ → ℕ) : Prop :=
  ∀ i, B.link p (u i) (u (i+1)) (m i) (m (i+1))

theorem run_of_chain {p : Pt} {u : ℕ → Step} {m : ℕ → ℕ} (h : B.chain p u m) :
    Run p u m := ⟨strictMono_nat_of_lt_succ fun i => (h i).1,fun i => (h i).2.1⟩

/-- A limit at an allowed height contradicts closure preservation. The entire
subfamily missing the limit is closed under taking its union in the space. -/
theorem chain_forbidden {p : Pt} {u : ℕ → Step} {m : ℕ → ℕ} (h : B.chain p u m) :
    ¬ A.ok p (peak u p) := by
  intro ok
  have r := B.run_of_chain h
  obtain ⟨f,hf,lim⟩ := r.exists_limit A ok
  let G := {V ∈ B.sets | f ∉ V}
  have all (i : ℕ) : (u i).element A ∈ ⋃₀ G := by
    obtain ⟨V,hV,hi,hout⟩ :=
      (B.witness (u i) (u (i+1))).choose_spec.2 (h i).2.2.1
    refine mem_sUnion.mpr ⟨V,⟨hV,hout f ?_⟩,hi⟩
    intro y hy
    exact (hf y).trans (r.frozen (i+1) y (disjoint_left.mp (h i).2.2.2 hy))
  have inside := (B.closed G (fun _ hv => hv.1)).mem_of_tendsto lim
    (Eventually.of_forall all)
  obtain ⟨V,hV,fV⟩ := mem_sUnion.mp inside
  exact hV.2 fV

end Layer
end M0356