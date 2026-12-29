import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Membership
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.SpectatorInsert
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Missing
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.LinearRank

noncomputable section
open scoped Classical
namespace ACG

variable {A K : Type} [Field K] {N : A → A → Prop} {n : ℕ}
  {S : Finset A} {y : A} {f : List A → K}

theorem trace_at_spectator (hu : universal N S) (hy : y ∉ S) (hn : 0 < n)
    (hf : f ∈ GraphTrace K N (n+1)) : (fun w => f (y :: w)) ∈ GraphTrace K N n := by
  obtain ⟨hd, hg, hs⟩ := mem_graphTrace.mp hf
  have hdeg : deg n (fun w => f (y :: w)) := by
    intro w hw
    simpa only [List.length_cons, Nat.add_right_cancel_iff] using hd (y :: w) hw
  refine mem_graphTrace.mpr ⟨hdeg, ?_, ?_⟩
  · intro l a b r hab
    exact hg (y :: l) a b r hab
  · intro w
    change f (y :: w) = sgn K n * f (y :: w.rotate 1)
    cases w with
    | nil =>
      have hz : f [y] = 0 := by
        by_contra h
        have hh : 0 = n := hdeg [] h
        omega
      simp [hz]
    | cons x w =>
      have hswap : f (y :: x :: w) + f (x :: y :: w) = 0 := by
        rcases hu y hy x with h | h
        · exact hg [] y x w h
        · rw [add_comm]
          exact hg [] x y w h
      rw [eq_neg_of_add_eq_zero_left hswap, hs (x :: y :: w), Spectator.sgn_succ K hn]
      simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, neg_mul, neg_neg]

theorem core_le_trace (K : Type) [Field K] {A : Type} [Fintype A] [DecidableEq A]
    (N : A → A → Prop) (S : Finset A) (n : ℕ) :
    Module.finrank K (CoreTrace K N S n) ≤ Module.finrank K (GraphTrace K N n) := by
  apply Submodule.finrank_mono
  intro f hf
  obtain ⟨he, hg, hs⟩ := mem_coreTrace.mp hf
  exact mem_graphTrace.mpr ⟨fun w hw => (he w hw).1, hg, hs⟩

variable [Fintype A] [DecidableEq A]

private def traceRecord (K : Type) [Field K] (hu : universal N S) (hn : 0 < n) :
    GraphTrace K N (n+1) →ₗ[K]
      ((↥(Sᶜ) → GraphTrace K N n) × (Missing N S (n+1) → K)) where
  toFun g := (fun z => ⟨fun t => g.val (z.val :: t),
    trace_at_spectator hu (Finset.mem_compl.mp z.property) hn g.property⟩,
    fun w => g.val w.val)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private theorem traceRecord_range (hu : universal N S) (hn : 0 < n) :
    Module.finrank K (LinearMap.range (traceRecord K hu hn)) ≤
      Sᶜ.card * Module.finrank K (GraphTrace K N n) + missN N S (n+1) := by
  refine (LinearMap.range (traceRecord K hu hn)).finrank_le.trans ?_
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul, Module.finrank_pi, missing_card]


private theorem traceRecord_core [CharZero K] (hp : Poset N) (hu : universal N S)
    (hn : 0 < n) {g : GraphTrace K N (n+1)}
    (h0 : traceRecord K hu hn g = 0) : g.val ∈ CoreTrace K N S (n+1) := by
  obtain ⟨hd, hg, hs⟩ := mem_graphTrace.mp g.property
  have hzero (y : A) (hy : y ∉ S) (w : List A) : g.val (y :: w) = 0 := by
    let z : ↥(Sᶜ) := ⟨y, Finset.mem_compl.mpr hy⟩
    exact congrArg (fun t : GraphTrace K N n => t.val w) (congrFun (congrArg Prod.fst h0) z)
  have hmiss (w : List A) (hw : w.length = n+1) (hm : ¬ S ⊆ w.toFinset)
      (hnorm : normal N w) : g.val w = 0 :=
    congrFun (congrArg Prod.snd h0) ⟨w, hw, hm, hnorm⟩
  refine mem_coreTrace.mpr ⟨?_, hg, hs⟩
  intro w hw
  refine ⟨hd w hw, Finset.Subset.antisymm ?_ ?_⟩
  · intro y hy
    by_contra hys
    obtain ⟨l, t, rfl⟩ := List.mem_iff_append.mp (List.mem_toFinset.mp hy)
    have he := Spectator.shift hg (hu y hys) [] l t
    simp only [List.nil_append, hzero y hys] at he
    exact hw ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  · by_contra hm
    exact hw (graph_missing_zero hp hg hmiss w (hd w hw) hm)

theorem trace_bound (K : Type) [Field K] [CharZero K] {A : Type} [Fintype A] [DecidableEq A]
    {N : A → A → Prop} {S : Finset A} (hgr : GrowthData N S) {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank K (GraphTrace K N (n+1)) ≤
      Module.finrank K (CoreTrace K N S (n+1)) +
      Sᶜ.card * Module.finrank K (GraphTrace K N n) + missN N S (n+1) := by
  have hpos : 0 < n := by omega
  have hu := hgr.2.2.1
  let R := traceRecord K hu hpos
  let E : LinearMap.ker R →ₗ[K] CoreTrace K N S (n+1) :=
    { toFun := fun g => ⟨g.val.val, traceRecord_core hgr.1 hu hpos (LinearMap.mem_ker.mp g.property)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective E := by
    intro g h he
    have he' := congrArg (fun x : CoreTrace K N S (n+1) => x.val) he
    exact Subtype.ext (Subtype.ext he')
  have hk := LinearMap.finrank_le_finrank_of_injective (f := E) hi
  rw [← R.finrank_range_add_finrank_ker, Nat.add_comm (Module.finrank K (LinearMap.range R)),
    Nat.add_assoc]
  exact Nat.add_le_add hk (traceRecord_range hu hpos)

end ACG
