import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve
import Conjectures.Bsd.S1P751HxUnitObject

/- Weighted subspace flags, adapted bases and the three-column inequalities. -/

/-!
Finite real flags as formal sums of subspaces. A signed multiple of the
ambient space records the common translation of the levels.
-/
noncomputable section
namespace ReefObstruction

open scoped Classical
open Module

abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sub (n : ℕ) := Submodule ℝ (Eu n)
abbrev Profile (n : ℕ) := Sub n →₀ ℝ
abbrev Operator (n : ℕ) := Module.End ℝ (Eu n)
abbrev Frame (n : ℕ) := Eu n ≃ₗ[ℝ] Eu n

variable {n : ℕ}

def admissible (x : Profile n) : Prop := ∀ U : Sub n, U ≠ ⊤ → 0 ≤ x U

def nested (x : Profile n) : Prop :=
  ∀ U ∈ x.support, ∀ V ∈ x.support, U ≤ V ∨ V ≤ U

def mass (x : Profile n) (V : Sub n) : ℝ :=
  x.sum fun U a => a * (finrank ℝ (U ⊓ V : Sub n) : ℝ)

def pairing (x y : Profile n) : ℝ :=
  y.sum fun V b => b * mass x V

def normSq (x : Profile n) : ℝ := pairing x x

def distSq (x y : Profile n) : ℝ := normSq x + normSq y - 2 * pairing x y

def gap (x y z w : Profile n) : ℝ :=
  distSq x y + distSq y z + distSq z w + distSq w x - distSq x z - distSq y w

def pr (U : Sub n) : Operator n := U.starProjection.toLinearMap

def op (g : Frame n) (x : Profile n) : Operator n :=
  x.sum fun U a => a • pr (U.map g.toLinearMap)

def tr (T : Operator n) : ℝ := LinearMap.trace ℝ (Eu n) T

def dot (A B : Operator n) : ℝ := tr (A * B)

def sq (A : Operator n) : ℝ := dot A A

/-- Euler equations for a Gaussian penalty in logarithmic singular values. -/
def Positioned (n : ℕ) : Prop :=
  ∀ (F : Profile n), admissible F → ∀ t : ℝ, 0 < t →
    ∃ (g : Frame n) (u v : OrthonormalBasis (Fin n) ℝ (Eu n)) (a : Fin n → ℝ),
      (∀ i, g (u i) = Real.exp (-t * a i) • v i) ∧
      (∀ i, op g F (v i) = a i • v i)

def Balance (n : ℕ) : Prop :=
  ∀ (F : Profile n), admissible F → ∀ c : ℝ,
    (∀ H : Profile n, admissible H → nested H → 2 * pairing F H ≤ c + normSq H) →
    ∀ ε : ℝ, 0 < ε → ∃ g : Frame n, sq (op g F) ≤ c + ε

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}

variable (x y z : Profile n) (U : Sub n) (a : ℝ) (g : Frame n)

theorem mass_add_left : mass (x + y) U = mass x U + mass y U :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ => fun _ _ => add_mul ..)

theorem mass_smul_left : mass (a • x) U = a * mass x U := by
  unfold mass
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => mul_assoc ..

theorem mass_single (V : Sub n) :
    mass (Finsupp.single U a) V = a * (finrank ℝ (U ⊓ V : Sub n) : ℝ) :=
  Finsupp.sum_single_index (zero_mul _)

theorem pairing_comm : pairing x y = pairing y x := by
  unfold pairing mass
  simp only [Finsupp.mul_sum]
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun V _ => Finsupp.sum_congr fun W _ => ?_
  rw [inf_comm, mul_left_comm]

theorem pairing_add_right : pairing x (y + z) = pairing x y + pairing x z :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ => fun _ _ => add_mul ..)

theorem pairing_add_left : pairing (x + y) z = pairing x z + pairing y z := by
  rw [pairing_comm, pairing_add_right, pairing_comm z x, pairing_comm z y]

theorem pairing_smul_right : pairing x (a • y) = a * pairing x y := by
  unfold pairing
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => mul_assoc ..

theorem pairing_smul_left : pairing (a • x) y = a * pairing x y := by
  rw [pairing_comm, pairing_smul_right, pairing_comm y]

@[simp] theorem mass_zero : mass 0 U = 0 := by simp [mass]
@[simp] theorem pairing_zero_right : pairing x 0 = 0 := by simp [pairing]
@[simp] theorem pairing_zero_left : pairing 0 x = 0 := by rw [pairing_comm, pairing_zero_right]
@[simp] theorem normSq_zero : normSq (0 : Profile n) = 0 := pairing_zero_left _

theorem pairing_single_right : pairing x (Finsupp.single U a) = a * mass x U :=
  Finsupp.sum_single_index (zero_mul _)

theorem pairing_single_left : pairing (Finsupp.single U a) x = a * mass x U := by
  rw [pairing_comm, pairing_single_right]

theorem op_add : op g (x + y) = op g x + op g y :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ => fun _ _ => add_smul ..)

theorem op_smul : op g (a • x) = a • op g x := by
  unfold op
  rw [Finsupp.sum_smul_index (h := fun (U : Sub n) (c : ℝ) => c • pr (U.map g.toLinearMap)) (fun _ => zero_smul _ _), Finsupp.smul_sum]
  exact Finsupp.sum_congr fun _ _ => mul_smul ..

@[simp] theorem op_zero : op g 0 = 0 := by simp [op]

theorem admissible_zero : admissible (0 : Profile n) := fun _ _ => le_rfl

theorem nested_zero : nested (0 : Profile n) := by simp [nested]

theorem admissible_add {x y : Profile n} (hx : admissible x) (hy : admissible y) :
    admissible (x + y) := fun V h => add_nonneg (hx V h) (hy V h)

theorem admissible_smul {x : Profile n} {a : ℝ} (ha : 0 ≤ a) (hx : admissible x) :
    admissible (a • x) := fun V h => mul_nonneg ha (hx V h)

theorem nested_smul {x : Profile n} (a : ℝ) (hx : nested x) : nested (a • x) := by
  intro U hU V hV
  exact hx U (Finsupp.support_smul hU) V (Finsupp.support_smul hV)

theorem distSq_comm : distSq x y = distSq y x := by
  rw [distSq, distSq, pairing_comm, add_comm]

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module

variable {n : ℕ}

theorem pr_symmetric (U : Sub n) : (pr U).IsSymmetric :=
  U.starProjection_isSymmetric

theorem pr_mem (U : Sub n) (v : Eu n) : pr U v ∈ U :=
  U.starProjection_apply_mem v

theorem pr_fix {U : Sub n} {v : Eu n} (hv : v ∈ U) : pr U v = v :=
  Submodule.starProjection_eq_self_iff.mpr hv

theorem pr_norm_le (U : Sub n) (v : Eu n) : ‖pr U v‖ ≤ ‖v‖ :=
  U.norm_starProjection_apply_le v

theorem pr_inner (U : Sub n) (v : Eu n) : ⟪v, pr U v⟫ = ‖pr U v‖ ^ 2 := by
  have h := pr_symmetric U v (pr U v)
  rw [pr_fix (pr_mem U v), real_inner_self_eq_norm_sq] at h
  exact h.symm

theorem pr_mul_of_le {U V : Sub n} (h : U ≤ V) : pr V * pr U = pr U :=
  LinearMap.ext fun v => pr_fix (h (pr_mem U v))

theorem pr_apply_of_le {U V : Sub n} (h : U ≤ V) (v : Eu n) :
    pr U (pr V v) = pr U v := by
  apply ext_inner_right ℝ
  intro w
  rw [pr_symmetric U, pr_symmetric V, pr_fix (h (pr_mem U w)), pr_symmetric U]

theorem pr_norm_mono {U V : Sub n} (h : U ≤ V) (v : Eu n) :
    ‖pr U v‖ ≤ ‖pr V v‖ := by
  simpa only [pr_apply_of_le h] using pr_norm_le U (pr V v)

theorem pr_trace (U : Sub n) : tr (pr U) = (finrank ℝ U : ℝ) := by
  let p := U.orthogonalProjectionOnto.toLinearMap
  have hp : p.comp U.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (pr_fix v.property)
  change LinearMap.trace ℝ (Eu n) (U.subtype.comp p) = _
  rw [LinearMap.trace_comp_comm', hp, LinearMap.trace_id]

theorem sq_eq_sum_norm_sq {A : Operator n} (h : A.IsSymmetric)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (Eu n)) :
    sq A = ∑ i, ‖A (b i)‖ ^ 2 := by
  rw [sq, dot, tr, LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ =>
    (h (b i) (A (b i))).symm.trans (real_inner_self_eq_norm_sq _)

theorem operator_sq_nonneg {A : Operator n} (h : A.IsSymmetric) : 0 ≤ sq A := by
  rw [sq_eq_sum_norm_sq h (EuclideanSpace.basisFun (Fin n) ℝ)]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Cyclicity puts the same projection on both sides of the product. -/
theorem pr_dot_sum (U V : Sub n) {ι : Type} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (Eu n)) :
    dot (pr U) (pr V) = ∑ i, ‖pr V (pr U (b i))‖ ^ 2 := by
  have h := LinearMap.trace_mul_cycle ℝ (pr U) (pr V) (pr U)
  rw [pr_mul_of_le (le_refl U)] at h
  rw [dot, tr, ← h, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪b i, pr U (pr V (pr U (b i)))⟫ = _
  rw [← pr_symmetric U, pr_inner]

theorem pr_dot_ge (U V : Sub n) :
    (finrank ℝ (U ⊓ V : Sub n) : ℝ) ≤ dot (pr U) (pr V) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h : dot (pr U) (pr (U ⊓ V)) = tr (pr (U ⊓ V)) := by
    rw [dot, pr_mul_of_le inf_le_left]
  rw [← pr_trace, ← h, pr_dot_sum _ _ b, pr_dot_sum _ V b]
  exact Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (pr_norm_mono inf_le_right _) _

theorem pr_dot_of_comparable {U V : Sub n} (h : U ≤ V ∨ V ≤ U) :
    dot (pr U) (pr V) = (finrank ℝ (U ⊓ V : Sub n) : ℝ) := by
  rcases h with h | h
  · rw [dot, tr, LinearMap.trace_mul_comm, pr_mul_of_le h, inf_eq_left.mpr h]
    exact pr_trace U
  · rw [dot, pr_mul_of_le h, inf_eq_right.mpr h, pr_trace]

end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module

variable {n : ℕ}

variable {x y : Profile n}

theorem op_symmetric (g : Frame n) (x : Profile n) : (op g x).IsSymmetric := by
  unfold op Finsupp.sum
  refine Finset.sum_induction _ (fun A : Operator n => A.IsSymmetric)
    (fun _ _ ha hb => ha.add hb) LinearMap.IsSymmetric.zero ?_
  intro U _
  exact LinearMap.IsSymmetric.smul (by simp) (pr_symmetric _)

theorem pr_frame_inf_rank (g : Frame n) (U V : Sub n) :
    finrank ℝ (U.map g.toLinearMap ⊓ V.map g.toLinearMap : Sub n) =
      finrank ℝ (U ⊓ V : Sub n) := by
  rw [← Submodule.map_inf g.toLinearMap g.injective]
  exact (Submodule.equivMapOfInjective g.toLinearMap g.injective (U ⊓ V)).finrank_eq.symm

theorem pr_frame_dot_eq (g : Frame n) {U V : Sub n} (h : U ≤ V ∨ V ≤ U) :
    dot (pr (U.map g.toLinearMap)) (pr (V.map g.toLinearMap)) =
      (finrank ℝ (U ⊓ V : Sub n) : ℝ) := by
  rw [pr_dot_of_comparable (h.imp Submodule.map_mono Submodule.map_mono), pr_frame_inf_rank]

theorem op_dot_expansion (g : Frame n) (x y : Profile n) :
    dot (op g x) (op g y) =
      ∑ V ∈ y.support, y V * ∑ U ∈ x.support, x U *
        dot (pr (U.map g.toLinearMap)) (pr (V.map g.toLinearMap)) := by
  unfold dot tr op Finsupp.sum
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro V _
  rw [mul_smul_comm, map_smul, smul_eq_mul, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, smul_eq_mul]

/-- For comparable cuts the term is exact, even for a signed translation.
Every other coefficient product is nonnegative. -/
theorem op_ge (g : Frame n) (hx : admissible x) (hy : admissible y) :
    pairing x y ≤ dot (op g x) (op g y) := by
  rw [op_dot_expansion]
  simp only [pairing, mass, Finsupp.sum]
  apply Finset.sum_le_sum
  intro V _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro U _
  by_cases h : U ≤ V ∨ V ≤ U
  · rw [pr_frame_dot_eq g h]
  have hu : U ≠ ⊤ := fun e => h (Or.inr (by rw [e]; exact le_top))
  have hv : V ≠ ⊤ := fun e => h (Or.inl (by rw [e]; exact le_top))
  apply mul_le_mul_of_nonneg_left _ (hy V hv)
  apply mul_le_mul_of_nonneg_left _ (hx U hu)
  have bound := pr_dot_ge (U.map g.toLinearMap) (V.map g.toLinearMap)
  rw [pr_frame_inf_rank] at bound
  exact bound

theorem op_sq (g : Frame n) (hx : nested x) : sq (op g x) = normSq x := by
  rw [sq, op_dot_expansion]
  unfold normSq pairing mass Finsupp.sum
  apply Finset.sum_congr rfl
  intro V hV
  apply congrArg (fun t : ℝ => x V * t)
  apply Finset.sum_congr rfl
  intro U hU
  rw [pr_frame_dot_eq g (hx U hU V hV)]

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

namespace PairGeom

abbrev FlagBasis (n : ℕ) := Basis (Fin n) ℝ (Eu n)

/-- All coordinates of every vector of a coordinate space stay inside it. -/
def Coordinate (e : FlagBasis n) (U : Sub n) : Prop :=
  ∀ x ∈ U, ∀ i, e.repr x i ≠ 0 → e i ∈ U

def Adapted (e : FlagBasis n) (a : Profile n) : Prop :=
  ∀ U ∈ a.support, Coordinate e U

def MaxIncidence (e : FlagBasis n) (s : Finset (Sub n)) : Prop :=
  ∀ f : FlagBasis n, (∀ U ∈ s, ∀ i, e i ∈ U → f i ∈ U) →
    ∀ U ∈ s, ∀ i, f i ∈ U → e i ∈ U

theorem exists_maxIncidence (s : Finset (Sub n)) :
    ∃ e : FlagBasis n, MaxIncidence e s := by
  let inc (e : FlagBasis n) : Set (↥s × Fin n) := {p | e p.2 ∈ p.1.val}
  let e₀ : FlagBasis n := finBasisOfFinrankEq ℝ (Eu n) (by simp [Eu])
  obtain ⟨_, ⟨e, rfl⟩, h⟩ := (Set.range inc).toFinite.exists_maximal
    (Set.range_nonempty_iff_nonempty.mpr ⟨e₀⟩)
  refine ⟨e, ?_⟩
  intro f hf U hU i hi
  have hsub : inc e ⊆ inc f := fun p hp => hf _ p.1.property _ hp
  exact h (Set.mem_range_self f) hsub (show (⟨U,hU⟩,i) ∈ inc f from hi)

theorem combination_mem (e : FlagBasis n) (c : Fin n →₀ ℝ) (U : Sub n)
    (h : ∀ i ∈ c.support, e i ∈ U) :
    Finsupp.linearCombination ℝ e c ∈ U := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact U.sum_mem fun i hi => U.smul_mem _ (h i hi)

/-- For a chain of spaces, one member of a nonempty family of vectors
    has the fewest incidences, with respect to inclusion. -/
theorem least_incidence (e : FlagBasis n) (b : Profile n) (nb : nested b)
    (s : Finset (Fin n)) (hs : s.Nonempty) :
    ∃ j ∈ s, ∀ V ∈ b.support, e j ∈ V → ∀ i ∈ s, e i ∈ V := by
  let hit (i : Fin n) := b.support.filter fun V => e i ∈ V
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image (fun i => (hit i).card) hs
  refine ⟨j,hj,?_⟩
  intro V hV hjV i hi
  by_contra hnot
  have hlt : hit i ⊂ hit j := by
    constructor
    · intro W hW
      obtain ⟨hw,hiw⟩ := Finset.mem_filter.mp hW
      refine Finset.mem_filter.mpr ⟨hw, ?_⟩
      rcases nb V hV W hw with hvw | hwv
      · exact hvw hjV
      · exact (hnot (hwv hiw)).elim
    · intro h
      exact hnot (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hV,hjV⟩))).2
  exact (not_lt_of_ge (hmin i hi)) (Finset.card_lt_card hlt)

/-- If a cut is missing a coordinate, remove the inside coordinates of a
    witness vector. Exchanging one basis vector then improves incidence. -/
theorem adapted_of_max (a b : Profile n) (na : nested a) (nb : nested b)
    (e : FlagBasis n) (he : MaxIncidence e (a.support ∪ b.support)) :
    Adapted e a := by
  intro U hU x hx i hi
  by_contra hnot
  let c := (e.repr x).filter fun k => e k ∉ U
  have hc (k) : k ∈ c.support ↔ e k ∉ U ∧ e.repr x k ≠ 0 := by
    simp [c, Finsupp.mem_support_iff, and_comm]
  have hy : Finsupp.linearCombination ℝ e c ∈ U := by
    have hin : Finsupp.linearCombination ℝ e (e.repr x - c) ∈ U := by
      apply combination_mem
      intro k hk
      by_contra hn
      apply Finsupp.mem_support_iff.mp hk
      simp [c, hn]
    rw [map_sub, e.linearCombination_repr] at hin
    simpa only [sub_sub_cancel] using U.sub_mem hx hin
  obtain ⟨j,hj,hsmall⟩ := least_incidence e b nb c.support ⟨i,(hc i).mpr ⟨hnot,hi⟩⟩
  let y := Finsupp.linearCombination ℝ e c
  have hli : LinearIndependent ℝ (Function.update (⇑e) j y) :=
    e.linearIndependent.update j y ⟨1, one_mem _, c,
      mem_nonZeroDivisors_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj), one_smul ℝ y⟩
  let _ : Nonempty (Fin n) := ⟨j⟩
  have hd : Fintype.card (Fin n) = finrank ℝ (Eu n) := by simp [Eu]
  let f := basisOfLinearIndependentOfCardEqFinrank hli hd
  have hf : ⇑f = Function.update (⇑e) j y :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli hd
  have hju := ((hc j).mp hj).1
  apply hju
  apply he f _ U (Finset.mem_union_left _ hU) j
  · simpa only [hf, Function.update_self] using (show y ∈ U from hy)
  intro V hV k hk
  rw [hf]
  by_cases heq : k = j
  · subst k
    rw [Function.update_self]
    rcases Finset.mem_union.mp hV with hA | hB
    · rcases na V hA U hU with hvu | huv
      · exact (hju (hvu hk)).elim
      · exact huv hy
    · exact combination_mem e c V (hsmall V hB hk)
  · rw [Function.update_of_ne heq]
    exact hk

theorem common_basis (a b : Profile n) (na : nested a) (nb : nested b) :
    ∃ e : FlagBasis n, Adapted e a ∧ Adapted e b := by
  obtain ⟨e,he⟩ := exists_maxIncidence (a.support ∪ b.support)
  refine ⟨e, adapted_of_max a b na nb e he, adapted_of_max b a nb na e ?_⟩
  rwa [Finset.union_comm]

end PairGeom

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

namespace PairGeom

def space (e : FlagBasis n) (I : Finset (Fin n)) : Sub n :=
  Submodule.span ℝ (Set.range fun i : ↥I => e i)

def indices (e : FlagBasis n) (U : Sub n) : Finset (Fin n) :=
  Finset.univ.filter fun i => e i ∈ U

theorem mem_indices (e : FlagBasis n) (U : Sub n) (i : Fin n) :
    i ∈ indices e U ↔ e i ∈ U := by simp [indices]

theorem repr_mem_space (e : FlagBasis n) (I : Finset (Fin n)) (x : Eu n)
    (hx : x ∈ space e I) (i : Fin n) (hi : e.repr x i ≠ 0) : i ∈ I := by
  by_contra hnot
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx with ⟨c,rfl⟩
  apply hi
  rw [← Basis.coord_apply, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hji : j.val ≠ i := fun hj => hnot (hj ▸ j.property)
  simp [Basis.coord_apply, hji]

theorem basis_mem_space (e : FlagBasis n) (I : Finset (Fin n)) (i : Fin n) :
    e i ∈ space e I ↔ i ∈ I := by
  constructor
  · exact fun hi => repr_mem_space e I _ hi i (by simp)
  · exact fun hi => Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

theorem coordinate_space (e : FlagBasis n) (I : Finset (Fin n)) :
    Coordinate e (space e I) :=
  fun x hx i hi => (basis_mem_space e I i).mpr (repr_mem_space e I x hx i hi)

theorem space_indices (e : FlagBasis n) (U : Sub n) (hu : Coordinate e U) :
    space e (indices e U) = U := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact (mem_indices e U i).mp i.property
  · intro x hx
    rw [← e.linearCombination_repr x]
    apply combination_mem
    exact fun i hi => (basis_mem_space ..).mpr ((mem_indices ..).mpr
      (hu x hx i (Finsupp.mem_support_iff.mp hi)))

theorem indices_space (e : FlagBasis n) (I : Finset (Fin n)) :
    indices e (space e I) = I := by
  ext i
  rw [mem_indices, basis_mem_space]

theorem space_mono (e : FlagBasis n) {I J : Finset (Fin n)} (h : I ⊆ J) :
    space e I ≤ space e J := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  exact (basis_mem_space ..).mpr (h i.property)

theorem space_univ (e : FlagBasis n) : space e Finset.univ = ⊤ := by
  have h := space_indices e ⊤ (fun _ _ _ _ => Submodule.mem_top)
  simpa [indices] using h

theorem space_inter (e : FlagBasis n) (I J : Finset (Fin n)) :
    space e (I ∩ J) = space e I ⊓ space e J := by
  have hc : Coordinate e (space e I ⊓ space e J) :=
    fun x h i hi => ⟨coordinate_space e I x h.1 i hi, coordinate_space e J x h.2 i hi⟩
  have he : indices e (space e I ⊓ space e J) = I ∩ J := by
    ext i
    simp only [mem_indices, Submodule.mem_inf, basis_mem_space, Finset.mem_inter]
  rw [← he]
  exact space_indices _ _ hc

theorem rank_space (e : FlagBasis n) (I : Finset (Fin n)) :
    finrank ℝ (space e I) = I.card := by
  have hi := e.linearIndependent.comp (fun i : ↥I => i.val) Subtype.val_injective
  exact (finrank_span_eq_card hi).trans (Fintype.card_coe I)

def cutRank (e : FlagBasis n) (V : Sub n) (I : Finset (Fin n)) : ℝ :=
  finrank ℝ (space e I ⊓ V : Sub n)

theorem cutRank_empty (e : FlagBasis n) (V : Sub n) : cutRank e V ∅ = 0 := by
  have h := Submodule.finrank_mono (show space e ∅ ⊓ V ≤ space e ∅ from inf_le_left)
  rw [rank_space, Finset.card_empty] at h
  unfold cutRank
  rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero]

theorem cutRank_super (e : FlagBasis n) (V : Sub n) (I J : Finset (Fin n)) :
    cutRank e V I + cutRank e V J ≤ cutRank e V (I ∪ J) + cutRank e V (I ∩ J) := by
  have hl : (space e I ⊓ V) ⊔ (space e J ⊓ V) ≤ space e (I ∪ J) ⊓ V :=
    sup_le (inf_le_inf (space_mono e Finset.subset_union_left) le_rfl)
      (inf_le_inf (space_mono e Finset.subset_union_right) le_rfl)
  have he : (space e I ⊓ V) ⊓ (space e J ⊓ V) = space e (I ∩ J) ⊓ V := by
    rw [space_inter]
    ext x
    simp only [Submodule.mem_inf]
    tauto
  unfold cutRank
  norm_cast
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, he]
  exact Nat.add_le_add_right (Submodule.finrank_mono hl) _

def height (e : FlagBasis n) (x : Profile n) (i : Fin n) : ℝ :=
  x.sum fun U a => if e i ∈ U then a else 0

theorem sum_height (e : FlagBasis n) (x : Profile n) (p : Fin n → ℝ) :
    ∑ i, height e x i * p i = x.sum fun U a => a * ∑ i ∈ indices e U, p i := by
  simp only [height, Finsupp.sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  simp [indices, Finset.mul_sum, Finset.sum_filter, ite_mul]

theorem mass_coordinates (e : FlagBasis n) (x : Profile n) (hx : Adapted e x)
    (J : Finset (Fin n)) :
    mass x (space e J) = ∑ i ∈ J, height e x i := by
  have h := sum_height e x (fun i => if i ∈ J then 1 else 0)
  rw [show (∑ i, height e x i * (if i ∈ J then (1:ℝ) else 0)) =
      ∑ i ∈ J, height e x i by simp] at h
  rw [h]
  apply Finsupp.sum_congr
  intro U hU
  have he : U ⊓ space e J = space e (indices e U ∩ J) := by
    rw [space_inter, space_indices e U (hx U hU)]
  rw [he, rank_space]
  simp

theorem pairing_coordinates (e : FlagBasis n) {x y : Profile n}
    (hx : Adapted e x) (hy : Adapted e y) :
    pairing x y = ∑ i, height e x i * height e y i := by
  simp_rw [mul_comm (height e x _) (height e y _)]
  rw [sum_height]
  apply Finsupp.sum_congr
  intro V hV
  exact congrArg (fun t => y V * t) (by
    simpa only [space_indices e V (hy V hV)] using mass_coordinates e x hx (indices e V))

end PairGeom

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

namespace PairGeom

/-- An upper part of an ordering, with no ties across its boundary. -/
def Upper (s : Fin n → ℝ) (I : Finset (Fin n)) : Prop :=
  ∀ i ∈ I, ∀ j, j ∉ I → s j < s i

theorem upper_univ (s : Fin n → ℝ) : Upper s Finset.univ :=
  fun _ _ j hj => (hj (Finset.mem_univ j)).elim

theorem upper_compared {s : Fin n → ℝ} {I J : Finset (Fin n)}
    (hi : Upper s I) (hj : Upper s J) : I ⊆ J ∨ J ⊆ I := by
  by_cases h : I ⊆ J
  · exact Or.inl h
  obtain ⟨i,hiI,hiJ⟩ := Finset.not_subset.mp h
  right
  intro j hjJ
  by_contra hjI
  exact (hi i hiI j hjI).not_ge (hj j hjJ i hiJ).le

/-- Greedy increments dominate a supermodular function on all subsets
    and attain equality on each upper part of the prescribed ordering. -/
theorem greedy (f : Finset (Fin n) → ℝ) (hzero : f ∅ = 0)
    (hsuper : ∀ I J, f I + f J ≤ f (I ∪ J) + f (I ∩ J))
    (s : Fin n → ℝ) (S : Finset (Fin n)) :
    ∃ p : Fin n → ℝ, (∀ I ⊆ S, f I ≤ ∑ i ∈ I, p i) ∧
      (∀ I ⊆ S, Upper s I → f I = ∑ i ∈ I, p i) ∧ f S = ∑ i ∈ S, p i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · refine ⟨fun _ => 0, ?_, ?_, by simp [hzero]⟩
      · intro I h
        simp [Finset.subset_empty.mp h, hzero]
      · intro I h _
        simp [Finset.subset_empty.mp h, hzero]
    obtain ⟨j,hj,hmin⟩ := S.exists_min_image s hS
    obtain ⟨q,hq,hupper,htot⟩ := ih (S.erase j) (Finset.erase_ssubset hj)
    let p := Function.update q j (f S - f (S.erase j))
    have unchanged (I : Finset (Fin n)) (h : j ∉ I) :
        ∑ i ∈ I, p i = ∑ i ∈ I, q i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
    have total : f S = ∑ i ∈ S, p i := by
      rw [← Finset.sum_erase_add S p hj, unchanged _ (Finset.notMem_erase j S), ← htot]
      simp only [p, Function.update_self]
      ring
    refine ⟨p, ?_, ?_, total⟩
    · intro I hI
      by_cases hjI : j ∈ I
      · have hu : I ∪ S.erase j = S := by
          ext i
          simp only [Finset.mem_union, Finset.mem_erase]
          by_cases h : i = j
          · subst i
            simp [hjI,hj]
          · exact ⟨fun h' => h'.elim (@hI i) And.right, fun hi => Or.inr ⟨h,hi⟩⟩
        have hcap : I ∩ S.erase j = I.erase j := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,hI h.2⟩⟩
        have ht := hsuper I (S.erase j)
        rw [hu,hcap] at ht
        rw [← Finset.sum_erase_add I p hjI, unchanged _ (Finset.notMem_erase j I)]
        simp only [p, Function.update_self]
        linarith only [ht, hq _ (Finset.erase_subset_erase j hI)]
      · rw [unchanged I hjI]
        exact hq I (Finset.subset_erase.mpr ⟨hI,hjI⟩)
    · intro I hI ht
      by_cases hjI : j ∈ I
      · have he : I = S := Finset.Subset.antisymm hI (fun i hi => by
          by_contra h
          exact (ht j hjI i h).not_ge (hmin i hi))
        rw [he]
        exact total
      · rw [unchanged I hjI]
        exact hupper I (Finset.subset_erase.mpr ⟨hI,hjI⟩) ht

end PairGeom

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

namespace PairGeom

/-- A profile supported on coordinate cuts in decreasing height order. -/
def Ordered (e : FlagBasis n) (s : Fin n → ℝ) (x : Profile n) : Prop :=
  ∀ U ∈ x.support, Coordinate e U ∧ Upper s (indices e U)

theorem Ordered.adapted {e : FlagBasis n} {s : Fin n → ℝ} {x : Profile n}
    (h : Ordered e s x) : Adapted e x := fun U hU => (h U hU).1

theorem Ordered.chain {e : FlagBasis n} {s : Fin n → ℝ} {x : Profile n}
    (h : Ordered e s x) : nested x := by
  intro U hU V hV
  obtain ⟨hu,hu'⟩ := h U hU
  obtain ⟨hv,hv'⟩ := h V hV
  rw [← space_indices e U hu, ← space_indices e V hv]
  exact (upper_compared hu' hv').imp (space_mono e) (space_mono e)

theorem height_add (e : FlagBasis n) (x y : Profile n) (i : Fin n) :
    height e (x+y) i = height e x i + height e y i := by
  apply Finsupp.sum_add_index'
  · intro U
    simp
  · intro U a b
    split <;> simp

theorem height_single (e : FlagBasis n) (S : Finset (Fin n)) (a : ℝ) (i : Fin n) :
    height e (Finsupp.single (space e S) a) i = if i ∈ S then a else 0 := by
  unfold height
  rw [Finsupp.sum_single_index (by simp)]
  by_cases hi : i ∈ S <;> simp [basis_mem_space, hi]

theorem Ordered.add_layer {e : FlagBasis n} {s : Fin n → ℝ} {x : Profile n}
    (hx : Ordered e s x) {S : Finset (Fin n)} (hS : Upper s S) (a : ℝ) :
    Ordered e s (x + Finsupp.single (space e S) a) := by
  intro U hU
  rcases Finset.mem_union.mp (Finsupp.support_add hU) with hu | hu
  · exact hx U hu
  · have he := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    subst U
    rw [indices_space]
    exact ⟨coordinate_space e S, hS⟩

theorem sorted_above (e : FlagBasis n) (s : Fin n → ℝ) (S : Finset (Fin n))
    (hS : Upper s S) (c : ℝ) (hc : ∀ i ∈ S, c ≤ s i) :
    ∃ x : Profile n, admissible x ∧ Ordered e s x ∧
      ∀ i, height e x i = if i ∈ S then s i - c else 0 := by
  induction S using Finset.strongInductionOn generalizing c with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact ⟨0, admissible_zero, by simp [Ordered], by simp [height]⟩
    obtain ⟨j,hj,hmin⟩ := S.exists_min_image s hn
    let I := S.filter fun i => s j < s i
    have hi : I ⊂ S := ⟨Finset.filter_subset _ _, fun h =>
      (lt_irrefl _) (Finset.mem_filter.mp (h hj)).2⟩
    have hui : Upper s I := by
      intro i hI k hk
      obtain ⟨his,hsi⟩ := Finset.mem_filter.mp hI
      by_cases hks : k ∈ S
      · exact lt_of_le_of_lt (le_of_not_gt (fun h => hk (Finset.mem_filter.mpr ⟨hks,h⟩))) hsi
      · exact hS i his k hks
    obtain ⟨x,hx,ho,hh⟩ := ih I hi hui (s j) (fun i h => (Finset.mem_filter.mp h).2.le)
    have ha : admissible (Finsupp.single (space e S) (s j - c)) := by
      intro U _
      rw [Finsupp.single_apply]
      split
      · exact sub_nonneg.mpr (hc j hj)
      · exact le_rfl
    refine ⟨_, admissible_add hx ha, ho.add_layer hS _, ?_⟩
    intro i
    rw [height_add, height_single, hh]
    by_cases h : i ∈ S
    · by_cases hij : s j < s i
      · simp [I,h,hij]
      · have he := le_antisymm (le_of_not_gt hij) (hmin i h)
        simp [I,h,he]
    · simp [I,h]

theorem exists_sorted (e : FlagBasis n) (s : Fin n → ℝ) :
    ∃ z : Profile n, admissible z ∧ Ordered e s z ∧ height e z = s := by
  obtain ⟨c,hc⟩ := (Set.finite_range s).bddBelow
  obtain ⟨x,hx,ho,hh⟩ := sorted_above e s Finset.univ (upper_univ s) c
    (fun i _ => hc (Set.mem_range_self i))
  have ha : admissible (Finsupp.single (space e Finset.univ) c) := by
    intro U hU
    simp [space_univ, Ne.symm hU]
  refine ⟨_,admissible_add hx ha, ho.add_layer (upper_univ s) c, ?_⟩
  funext i
  simp [height_add, height_single, hh]

end PairGeom

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

namespace PairGeom

theorem ordered_mass (e : FlagBasis n) (x z : Profile n) (hx : admissible x)
    (he : Adapted e x) (hz : Ordered e (height e x) z) (hh : height e z = height e x)
    (V : Sub n) : mass x V ≤ mass z V := by
  obtain ⟨p,hp,hu,_⟩ := greedy (cutRank e V) (cutRank_empty e V) (cutRank_super e V)
    (height e x) Finset.univ
  have hr (U : Sub n) (hc : Coordinate e U) :
      (finrank ℝ (U ⊓ V : Sub n) : ℝ) = cutRank e V (indices e U) := by
    rw [cutRank, space_indices e U hc]
  calc
    mass x V ≤ ∑ i, height e x i * p i := by
      rw [sum_height]
      apply Finset.sum_le_sum
      intro U hU
      dsimp only
      rw [hr U (he U hU)]
      by_cases ht : U = ⊤
      · subst U
        have heq : indices e ⊤ = Finset.univ := by simp [indices]
        rw [heq, hu _ (Finset.Subset.refl _) (upper_univ _)]
      · exact mul_le_mul_of_nonneg_left (hp _ (Finset.subset_univ _)) (hx U ht)
    _ = ∑ i, height e z i * p i := by rw [hh]
    _ = mass z V := by
      rw [sum_height]
      apply Finsupp.sum_congr
      intro U hU
      obtain ⟨hc,ho⟩ := hz U hU
      rw [hr U hc, hu _ (Finset.subset_univ _) ho]

/-- Sorting all heights of a coordinate profile preserves its squared norm
    and increases the pairing against every admissible profile. -/
theorem sorted_majorant (e : FlagBasis n) (x : Profile n) (hx : admissible x)
    (he : Adapted e x) :
    ∃ z : Profile n, admissible z ∧ nested z ∧ normSq z = normSq x ∧
      ∀ y : Profile n, admissible y → pairing x y ≤ pairing z y := by
  obtain ⟨z,ha,ho,hh⟩ := exists_sorted e (height e x)
  refine ⟨z,ha,ho.chain,?_,?_⟩
  · unfold normSq
    rw [pairing_coordinates e ho.adapted ho.adapted, pairing_coordinates e he he, hh]
  intro y hy
  apply Finset.sum_le_sum
  intro U _
  dsimp only
  by_cases ht : U = ⊤
  · subst U
    have heq : mass x ⊤ = mass z ⊤ := by
      have eq := mass_coordinates e x he Finset.univ
      rw [← hh, ← mass_coordinates e z ho.adapted, space_univ] at eq
      exact eq
    rw [heq]
  · exact mul_le_mul_of_nonneg_left (ordered_mass e x z hx he ho hh U) (hy U ht)

theorem adapted_add (e : FlagBasis n) {a b : Profile n} (ha : Adapted e a)
    (hb : Adapted e b) : Adapted e (a+b) := by
  intro U hU
  exact (Finset.mem_union.mp (Finsupp.support_add hU)).elim (ha U) (hb U)

theorem dist_nonneg_nested (x y : Profile n) (nx : nested x) (ny : nested y) :
    0 ≤ distSq x y := by
  obtain ⟨e,ex,ey⟩ := common_basis x y nx ny
  unfold distSq normSq
  rw [pairing_coordinates e ex ex, pairing_coordinates e ey ey, pairing_coordinates e ex ey,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_nonneg fun i _ => by
    nlinarith only [sq_nonneg (height e x i - height e y i)]

theorem dist_nonneg_sums (a b s h : Profile n)
    (ha : admissible a) (na : nested a) (hb : admissible b) (nb : nested b)
    (hs : admissible s) (ns : nested s) (hh : admissible h) (nh : nested h) :
    0 ≤ distSq (a+b) (s+h) := by
  obtain ⟨e,ea,eb⟩ := common_basis a b na nb
  obtain ⟨f,fs,fh⟩ := common_basis s h ns nh
  obtain ⟨x,hx,nx,ex,px⟩ := sorted_majorant e (a+b) (admissible_add ha hb) (adapted_add e ea eb)
  obtain ⟨y,_,ny,ey,py⟩ := sorted_majorant f (s+h) (admissible_add hs hh) (adapted_add f fs fh)
  have hp : pairing (a+b) (s+h) ≤ pairing x y := by
    refine (px _ (admissible_add hs hh)).trans ?_
    rw [pairing_comm x, pairing_comm x y]
    exact py _ hx
  have hd := dist_nonneg_nested x y nx ny
  unfold distSq at hd ⊢
  rw [ex,ey] at hd
  linarith only [hp,hd]

end PairGeom

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

theorem gap_eq_formal_dist (a b s : Profile n) :
    gap 0 a s b = distSq (a+b) s := by
  simp only [gap, distSq, normSq, pairing_zero_left, pairing_zero_right, pairing_add_left,
    pairing_add_right, pairing_comm s b, pairing_comm b a]
  ring

theorem gap_nonneg_origin (a b s : Profile n)
    (ha : admissible a) (na : nested a) (hb : admissible b) (nb : nested b)
    (hs : admissible s) (ns : nested s) : 0 ≤ gap 0 a s b := by
  rw [gap_eq_formal_dist]
  simpa only [add_zero] using PairGeom.dist_nonneg_sums a b s 0 ha na hb nb hs ns
    admissible_zero nested_zero

theorem add_pair_bound (a b s h : Profile n)
    (ha : admissible a) (na : nested a) (hb : admissible b) (nb : nested b)
    (hs : admissible s) (ns : nested s) (hh : admissible h) (nh : nested h)
    (r : ℝ) (hr : 0 < r) :
    2 * (pairing a h + pairing b h - pairing s h) ≤ r * gap 0 a s b + r⁻¹ * normSq h := by
  have hd := PairGeom.dist_nonneg_sums a b s (r⁻¹ • h) ha na hb nb hs ns
    (admissible_smul (inv_nonneg.mpr hr.le) hh) (nested_smul _ nh)
  have he : r * gap 0 a s b + r⁻¹ * normSq h - 2 * (pairing a h + pairing b h - pairing s h)
      = r * distSq (a+b) (s + r⁻¹ • h) := by
    rw [gap_eq_formal_dist]
    simp only [distSq, normSq, pairing_add_left, pairing_add_right, pairing_smul_left,
      pairing_smul_right, pairing_comm h s]
    field_simp
    ring
  exact sub_nonneg.mp (he.symm ▸ mul_nonneg hr.le hd)

theorem pair_move_bound (a b h : Profile n)
    (ha : admissible a) (na : nested a) (hb : admissible b) (nb : nested b)
    (hh : admissible h) (nh : nested h) (r : ℝ) (hr : 0 < r) :
    2 * (pairing a h - pairing b h) ≤ r * distSq a b + r⁻¹ * normSq h := by
  simpa only [gap_eq_formal_dist, add_zero, pairing_zero_left] using add_pair_bound a 0 b h ha na admissible_zero nested_zero hb nb hh nh r hr

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

theorem gap_origin_swap (a b s : Profile n) : gap 0 a s b = gap 0 b s a := by
  rw [gap_eq_formal_dist, gap_eq_formal_dist, add_comm a b]

/-- The error in testing the formal sum against its second summand. -/
theorem mixed_pair_bound (a b s : Profile n)
    (ha : admissible a) (na : nested a) (hb : admissible b) (nb : nested b)
    (hs : admissible s) (ns : nested s) (r : ℝ) (hr : 0 < r) :
    |2 * (pairing s b - pairing a b - normSq b)| ≤ r * gap 0 a s b + r⁻¹ * normSq b := by
  refine abs_le.mpr ⟨?_,?_⟩
  · have h := add_pair_bound a b s b ha na hb nb hs ns hb nb r hr
    rw [← show normSq b = pairing b b from rfl] at h
    linarith only [h]
  · have hp : 0 ≤ 1 + r⁻¹ := by positivity
    have hq := gap_nonneg_origin a ((1 + r⁻¹) • b) s ha na
      (admissible_smul hp hb) (nested_smul _ nb) hs ns
    have he : r * gap 0 a s b + r⁻¹ * normSq b - 2 * (pairing s b - pairing a b - normSq b)
        = r * gap 0 a s ((1 + r⁻¹) • b) := by
      simp only [gap_eq_formal_dist, distSq, normSq, pairing_add_left, pairing_add_right,
        pairing_smul_left, pairing_smul_right, pairing_comm b a, pairing_comm s b]
      field_simp
      ring
    rw [← sub_nonneg, he]
    exact mul_nonneg hr.le hq

/-- Opposite squared lengths of an origin rectangle. -/
theorem edge_bound (a b s : Profile n)
    (ha : admissible a) (na : nested a) (hb : admissible b) (nb : nested b)
    (hs : admissible s) (ns : nested s) (r : ℝ) (hr : 0 < r) :
    |distSq a s - normSq b| ≤ (1 + r) * gap 0 a s b + r⁻¹ * normSq b := by
  have h := abs_le.mp (mixed_pair_bound a b s ha na hb nb hs ns r hr)
  have hq := gap_nonneg_origin a b s ha na hb nb hs ns
  have he : distSq a s - normSq b =
      gap 0 a s b + 2 * (pairing s b - pairing a b - normSq b) := by
    simp only [gap_eq_formal_dist, distSq, normSq, pairing_add_left, pairing_add_right,
      pairing_comm b a, pairing_comm s b]
    ring
  rw [he]
  exact abs_le.mpr ⟨by linarith only [h.1,hq], by linarith only [h.2]⟩

/-- Two-sided energy bound with freely chosen Young parameter. -/
theorem energy_bound (a b s : Profile n)
    (ha : admissible a) (na : nested a) (hb : admissible b) (nb : nested b)
    (hs : admissible s) (ns : nested s) (r : ℝ) (hr : 0 < r) :
    |normSq s - normSq a - normSq b - 2 * pairing a b| ≤
      (1 + 2 * r) * gap 0 a s b + r⁻¹ * (normSq a + normSq b) := by
  have h := abs_le.mp (edge_bound a b s ha na hb nb hs ns r hr)
  have k := abs_le.mp (mixed_pair_bound b a s hb nb ha na hs ns r hr)
  rw [gap_origin_swap b a s, pairing_comm b a, pairing_comm s a] at k
  unfold distSq at h
  exact abs_le.mpr ⟨by linarith only [h.1,k.1], by linarith only [h.2,k.2]⟩

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module
variable {n : ℕ}

/-- The energy of the common top of the three-column cube, controlled
    by the three singleton energies and the six origin rectangles. -/
theorem triple_energy_upper (a b c x y z t : Profile n)
    (ha : admissible a) (na : nested a)
    (hb : admissible b) (nb : nested b)
    (hc : admissible c) (nc : nested c)
    (hx : admissible x) (nx : nested x)
    (hy : admissible y) (ny : nested y)
    (hz : admissible z) (nz : nested z)
    (ht : admissible t) (nt : nested t)
    (r : ℝ) (hr : 1 ≤ r) :
    normSq t ≤ normSq a + normSq b + normSq c +
      2 * (pairing a b + pairing b c + pairing c a) +
      100 * r * (gap 0 a x b + gap 0 b y c + gap 0 c z a +
        gap 0 a t y + gap 0 b t z + gap 0 c t x) +
      100 * r⁻¹ * (normSq a + normSq b + normSq c +
        normSq x + normSq y + normSq z + normSq t) := by
  have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
  -- Test the first rectangle against the common top.
  have htest := add_pair_bound a b x t ha na hb nb hx nx ht nt r hp
  have hAt := (abs_le.mp (edge_bound a y t ha na hy ny ht nt r hp)).2
  have hBt := (abs_le.mp (edge_bound b z t hb nb hz nz ht nt r hp)).2
  have hXt := (abs_le.mp (edge_bound x c t hx nx hc nc ht nt r hp)).1
  rw [gap_origin_swap x c t] at hXt
  unfold distSq at hAt hBt hXt
  have htop : normSq t ≤ normSq x + normSq y + normSq z -
      normSq a - normSq b - normSq c + r * gap 0 a x b +
      (1 + r) * (gap 0 a t y + gap 0 b t z + gap 0 c t x) +
      r⁻¹ * (normSq t + normSq y + normSq z + normSq c) := by
    linarith only [htest, hAt, hBt, hXt]
  have hX := (abs_le.mp (energy_bound a b x ha na hb nb hx nx r hp)).2
  have hY := (abs_le.mp (energy_bound b c y hb nb hc nc hy ny r hp)).2
  have hZ := (abs_le.mp (energy_bound c a z hc nc ha na hz nz r hp)).2
  -- Group the slack according to the multiplicity of each rectangle.
  have hfirst := mul_nonneg (show 0 ≤ 100 * r - (1 + 3 * r) by linarith only [hr])
    (gap_nonneg_origin a b x ha na hb nb hx nx)
  have hpair := mul_nonneg (show 0 ≤ 100 * r - (1 + 2 * r) by linarith only [hr])
    (add_nonneg (gap_nonneg_origin b c y hb nb hc nc hy ny)
      (gap_nonneg_origin c a z hc nc ha na hz nz))
  have hlast := mul_nonneg (show 0 ≤ 100 * r - (1 + r) by linarith only [hr])
    (add_nonneg (add_nonneg (gap_nonneg_origin a y t ha na hy ny ht nt)
      (gap_nonneg_origin b z t hb nb hz nz ht nt)) (gap_nonneg_origin c x t hc nc hx nx ht nt))
  have nonneg (u : Profile n) (hu : nested u) : 0 ≤ normSq u := by
    simpa only [distSq, normSq_zero, pairing_zero_right, mul_zero, add_zero, sub_zero] using
      PairGeom.dist_nonneg_nested u 0 hu nested_zero
  have hcost : 0 ≤ 100 * (normSq a + normSq b + normSq c +
      normSq x + normSq y + normSq z + normSq t) -
      (2 * (normSq a + normSq b + normSq c) + normSq t + normSq y + normSq z + normSq c) := by
    linarith only [nonneg a na, nonneg b nb, nonneg c nc, nonneg x nx,
      nonneg y ny, nonneg z nz, nonneg t nt]
  linarith only [htop, hX, hY, hZ, hfirst, hpair, hlast, mul_nonneg (inv_nonneg.mpr hp.le) hcost]

end ReefObstruction
end
