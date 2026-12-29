import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Topology
import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Steps

/-
SPDX-License-Identifier: Apache-2.0
Consequences of an inductive bound of one. Separate the two horizontal
levels and then separate disjoint closed subsets inside the resulting frontier.
-/
namespace SepDims359
open Set Filter Topology

def axis {D : Coloring} (x : D.space) := x.val.1
def reading {D : Coloring} (p : Pt) (x : D.space) := x.val.2 p

theorem axis_continuous (D : Coloring) : Continuous (axis (D := D)) :=
  continuous_fst.comp continuous_subtype_val

theorem reading_continuous (D : Coloring) (p : Pt) :
    Continuous (reading (D := D) p) :=
  (continuous_eval_const p).comp (continuous_snd.comp continuous_subtype_val)

def vertical (D : Coloring) (z : Step) (t : ℝ) : D.space :=
  ⟨(t,z.fn),by
    have rat (y) : RationalAt z.fn y := ⟨z.read y,rfl⟩
    exact ⟨fun y hy => (hy (rat y)).elim, fun y _ => rat y⟩⟩

theorem vertical_continuous (D : Coloring) (z : Step) : Continuous (vertical D z) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

structure Split {X : Type} [TopologicalSpace X] (Q : Set X) (f : X → ℝ) (a b : ℝ)
    (W Z : Set X) : Prop where
  cw : IsClosed W
  cz : IsClosed Z
  dis : Disjoint W Z
  cover : Q ⊆ W ∪ Z
  small : ∀ x ∈ Q, f x ≤ a → x ∈ W
  large : ∀ x ∈ Q, b ≤ f x → x ∈ Z

private theorem exists_split {X : Type} [TopologicalSpace X] {Q : Set X}
    (closed : IsClosed Q) (d : IndBound 1 Q) (f : X → ℝ) (cf : Continuous f)
    (a b : ℝ) (ab : a < b) : ∃ W Z, Split Q f a b W Z := by
  let F := {x : Q | f x.val ≤ a}
  let U := {x : Q | f x.val < b}
  have c : IsClosed F := isClosed_le (cf.comp continuous_subtype_val) continuous_const
  have o : IsOpen U := isOpen_lt (cf.comp continuous_subtype_val) continuous_const
  obtain ⟨V,ov,sub,top,emp⟩ := d F U c o (fun _ h => lt_of_le_of_lt h ab)
  have empty : frontier V = ∅ := by
    have : IsEmpty (frontier V) := emp
    exact eq_empty_of_forall_notMem fun x hx => this.false ⟨x,hx⟩
  have cl := isClopen_iff_frontier_eq_empty.mpr empty
  let v := @Subtype.val X (fun x => x ∈ Q)
  refine ⟨v '' V,v '' Vᶜ,closed.isClosedMap_subtype_val _ cl.isClosed,
    closed.isClosedMap_subtype_val _ ov.isClosed_compl,disjoint_left.mpr ?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact hy (show y ∈ V from (Subtype.ext eq : y = x).symm ▸ hx)
  · intro x hx
    by_cases h : (⟨x,hx⟩ : Q) ∈ V
    · exact Or.inl ⟨⟨x,hx⟩,h,rfl⟩
    · exact Or.inr ⟨⟨x,hx⟩,h,rfl⟩
  · exact fun x hx small => ⟨⟨x,hx⟩,sub small,rfl⟩
  · exact fun x hx big => ⟨⟨x,hx⟩,fun inV => not_lt_of_ge big (top (subset_closure inV)),rfl⟩

structure Wall (D : Coloring) where
  left : Set D.space
  right : Set D.space
  border : Set D.space
  ol : IsOpen left
  oright : IsOpen right
  dis : Disjoint left right
  zero : ∀ z, vertical D z 0 ∈ left
  one : ∀ z, vertical D z 1 ∈ right
  edge : ∀ x, x ∈ border ↔ x ∉ left ∧ x ∉ right
  separate : ∀ f : D.space → ℝ, Continuous f → ∀ a b : ℝ, a < b →
    ∃ W Z, Split border f a b W Z

theorem wall_of_ind (D : Coloring) (ind : IndBound 2 D.space) : Nonempty (Wall D) := by
  let F := {x : D.space | axis x ≤ 0}
  let G := {x : D.space | axis x < 1}
  have cf : IsClosed F := isClosed_le (axis_continuous D) continuous_const
  have og : IsOpen G := isOpen_lt (axis_continuous D) continuous_const
  obtain ⟨V,ov,small,big,d⟩ := ind F G cf og (fun x h => show axis x < 1 from lt_of_le_of_lt h zero_lt_one)
  refine ⟨⟨V,(closure V)ᶜ,frontier V,ov,isClosed_closure.isOpen_compl,
    disjoint_left.mpr (fun _ h n => n (subset_closure h)),
    fun _ => small (show (0 : ℝ) ≤ 0 from le_rfl),fun _ h => lt_irrefl (1 : ℝ) (big h),?_,
    exists_split isClosed_frontier d⟩⟩
  intro x
  rw [frontier,ov.interior_eq]
  simp only [Set.mem_sdiff,mem_compl_iff,not_not,and_comm]

namespace Wall
variable {D : Coloring} (B : Wall D)

/-- No nontrivial vertical segment can lie in the frontier. -/
theorem no_vertical (z : Step) {a b : ℝ} (ab : a < b)
    (inside : ∀ t ∈ Icc a b, vertical D z t ∈ B.border) : False := by
  obtain ⟨W,Z,split⟩ := B.separate axis (axis_continuous D) a b ab
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  obtain ⟨t,_,wt,zt⟩ := isPreconnected_closed_iff.mp isPreconnected_Icc
    (vertical D z ⁻¹' W) (vertical D z ⁻¹' Z)
    (split.cw.preimage (vertical_continuous D z)) (split.cz.preimage (vertical_continuous D z))
    (fun t ht => split.cover (inside t ht))
    ⟨a,ha,split.small _ (inside _ ha) le_rfl⟩ ⟨b,hb,split.large _ (inside _ hb) le_rfl⟩
  exact disjoint_left.mp split.dis wt zt

end Wall
end SepDims359
