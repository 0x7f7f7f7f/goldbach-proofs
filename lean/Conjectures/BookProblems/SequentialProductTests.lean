import Mathlib

/-!
Universal retracts and power tests for sequentially compact spaces and groups.

Context: Vaughan, Open Problems in Topology II, Chapter 29, Problems 518 and 519.
See the Goldbach formulations based on the work of The Formal Conjectures Authors
(Apache-2.0), google-deepmind/formal-conjectures at
3bc39c3ca064f803f3c959ece04039846e6b3b33, OpenProblemsInTopologyII/Chapter29.lean.
The results here do not decide either open problem.

Background: Ginsburg and Saks, Some applications of ultrafilters in topology,
Theorem 2.6 on powers, Lipparini, arXiv:1210.2120, Corollaries 2 and 3 on
families of filters, and Juhász and Vaughan, Countably compact hyperspaces
and Frolík sums, on packing spaces. We use countable support, separable
hulls and a branch construction to establish the simultaneous statement.
-/

open Filter Topology

namespace SeqProduct

/-- Each row is a subsequence of the preceding row. The diagonal is strictly increasing
and eventually satisfies every property that holds eventually along any fixed row. -/
private theorem diagonal (row : ℕ → ℕ → ℕ) (initial : StrictMono (row 0))
    (step : ∀ n, ∃ σ : ℕ → ℕ, StrictMono σ ∧ row (n + 1) = row n ∘ σ) :
    StrictMono (fun n => row n n) ∧
      ∀ m, Tendsto (fun n => row n n) atTop (map (row m) atTop) := by
  choose σ hσ hrow using step
  have mono : ∀ n, StrictMono (row n) := by
    intro n
    induction n with
    | zero => exact initial
    | succ n ih => rw [hrow n]; exact ih.comp (hσ n)
  constructor
  · refine strictMono_nat_of_lt_succ fun n => ?_
    rw [hrow n]
    exact mono n ((Nat.lt_succ_self n).trans_le ((hσ n).id_le (n + 1)))
  · intro m s hs
    obtain ⟨K, hK⟩ := mem_atTop_sets.mp (mem_map.mp hs)
    have tail : ∀ n ≥ m, ∀ k ≥ K, row n k ∈ s := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hK
      | succ n _ ih =>
        intro k hk
        rw [hrow n]
        exact ih (σ n k) (hk.trans ((hσ n).id_le k))
    exact mem_atTop_sets.mpr ⟨max m K, fun n hn => tail n (le_of_max_le_left hn) n
      (le_of_max_le_right hn)⟩

/-- A countable dependent product of sequentially compact spaces is sequentially compact. -/
theorem countable {ι : Type} [Countable ι] {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, SeqCompactSpace (X i)) : SeqCompactSpace (∀ i, X i) := by
  refine ⟨?_⟩
  intro x _
  cases isEmpty_or_nonempty ι
  · exact ⟨x 0, Set.mem_univ _, id, strictMono_id, tendsto_pi_nhds.mpr fun i => isEmptyElim i⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  -- At stage n, refine the current subsequence so coordinate e n converges.
  choose a σ hσ ha using fun (n : ℕ) (φ : ℕ → ℕ) =>
    SeqCompactSpace.tendsto_subseq (fun k => x (φ k) (e n))
  let row : ℕ → ℕ → ℕ := Nat.rec id (fun n φ => φ ∘ σ n φ)
  obtain ⟨hmono, hdiag⟩ := diagonal row strictMono_id fun n =>
    ⟨σ n (row n), hσ n (row n), rfl⟩
  have conv : ∀ i, ∃ b : X i, Tendsto (fun k => x (row k k) i) atTop (𝓝 b) := by
    intro i
    obtain ⟨n, rfl⟩ := he i
    have hn : Tendsto ((fun k => x k (e n)) ∘ row (n + 1)) atTop (𝓝 (a n (row n))) :=
      ha n (row n)
    exact ⟨_, (tendsto_map' hn).comp (hdiag (n + 1))⟩
  choose b hb using conv
  exact ⟨b, Set.mem_univ _, fun n => row n n, hmono, tendsto_pi_nhds.mpr hb⟩

end SeqProduct

namespace SeqProduct

/-- Points of the product that differ from the base point on at most countably many coordinates. -/
def supported {ι : Type} {X : ι → Type} (b : ∀ i, X i) : Set (∀ i, X i) :=
  {x | Set.Countable {i | x i ≠ b i}}

/-- The Σ-product based at any point is sequentially compact if all its factors are. -/
theorem supported_seq {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    (b : ∀ i, X i) (h : ∀ i, SeqCompactSpace (X i)) : SeqCompactSpace (supported b) := by
  classical
  rw [← isSeqCompact_iff_seqCompactSpace]
  intro x hx
  -- The whole sequence varies only on the countable union of its supports.
  let s : Set ι := ⋃ n, {i | x n i ≠ b i}
  have hs : s.Countable := Set.countable_iUnion fun n => hx n
  let : Countable s := hs.to_subtype
  let : SeqCompactSpace (∀ i : s, X i) := countable (X := fun i : s => X i) fun i => h i
  obtain ⟨a, φ, hφ, ha⟩ := SeqCompactSpace.tendsto_subseq (fun n (i : s) => x n i)
  -- Extend the limit on s by the base point on its complement.
  let y : ∀ i, X i := fun i => if hi : i ∈ s then a ⟨i, hi⟩ else b i
  refine ⟨y, hs.mono ?_, φ, hφ, tendsto_pi_nhds.mpr ?_⟩
  · intro i hi
    by_contra hi'
    exact hi (dite_eq_right hi')
  · intro i
    by_cases hi : i ∈ s
    · simpa only [Function.comp_apply, y, dite_eq_left hi] using tendsto_pi_nhds.mp ha ⟨i, hi⟩
    · have fixed : ∀ n, x n i = b i := by
        intro n
        by_contra hne
        exact hi (Set.mem_iUnion.mpr ⟨n, hne⟩)
      simp only [Function.comp_apply, fixed, y, dite_eq_right hi, tendsto_const_nhds]

/-- The subgroup of the full product consisting of points with countable support. -/
def sigmaGroup {ι : Type} (G : ι → Type) [∀ i, Group (G i)] : Subgroup (∀ i, G i) where
  carrier := supported (1 : ∀ i, G i)
  one_mem' := by
    change Set.Countable {i : ι | (1 : G i) ≠ 1}
    simp
  mul_mem' := by
    intro x y hx hy
    change Set.Countable {i | x i ≠ 1} at hx
    change Set.Countable {i | y i ≠ 1} at hy
    change Set.Countable {i | x i * y i ≠ 1}
    refine (hx.union hy).mono ?_
    intro i hi
    by_cases hxi : x i = 1
    · exact Or.inr fun hyi => hi (by rw [hxi, hyi, mul_one])
    · exact Or.inl hxi
  inv_mem' := by
    intro x hx
    change Set.Countable {i | (x i)⁻¹ ≠ 1}
    simpa only [inv_ne_one] using (show Set.Countable {i | x i ≠ 1} from hx)

/-- The Σ-product subgroup is sequentially compact in the induced topology. -/
theorem sigmaGroup_seq {ι : Type} (G : ι → Type) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (h : ∀ i, SeqCompactSpace (G i)) :
    SeqCompactSpace (sigmaGroup G) :=
  supported_seq (1 : ∀ i, G i) h

end SeqProduct

/-!
Small sequentially compact hulls. Choosing one subsequential limit for each
sequence avoids any separation assumption. In a group we can include the
algebraic operations without assuming their continuity. Continuity is used
in the separable group refinement to make a topological closure a subgroup.
-/

open Cardinal Filter Topology

namespace SeqProduct

/-- Expressions in countably many generators and countably many operations of
countable arity are well-founded trees. Their values form a small set closed
under these operations, even when the trees have unbounded finite branches. -/
private theorem operation_hull {X ι : Type} [Countable ι] (a : ℕ → X)
    (f : ι → (ℕ → X) → X) :
    ∃ S : Set X, (∀ n, a n ∈ S) ∧ #S ≤ 𝔠 ∧
      ∀ i (u : ℕ → X), (∀ n, u n ∈ S) → f i u ∈ S := by
  let arity : ℕ ⊕ ι → Type := Sum.elim (fun _ => Empty) (fun _ => ℕ)
  let eval : WType arity → X := WType.elim X fun
    | ⟨.inl n, _⟩ => a n
    | ⟨.inr i, v⟩ => f i v
  refine ⟨Set.range eval, fun n => ⟨.mk (.inl n) Empty.elim, rfl⟩, ?_, ?_⟩
  · refine mk_range_le.trans (WType.cardinalMk_le_of_le ?_)
    calc
      Cardinal.sum (fun i => 𝔠 ^ #(arity i)) ≤ Cardinal.sum (fun _ : ℕ ⊕ ι => 𝔠) := by
        refine Cardinal.sum_le_sum _ _ fun i => ?_
        have hi : #(arity i) ≤ ℵ₀ := by
          cases i <;> simp [arity]
        exact (power_le_power_left continuum_ne_zero hi).trans_eq continuum_power_aleph0
      _ = #(ℕ ⊕ ι) * 𝔠 := Cardinal.sum_const' _ _
      _ ≤ ℵ₀ * 𝔠 := mul_le_mul' mk_le_aleph0 le_rfl
      _ = 𝔠 := aleph0_mul_continuum
  · intro i u hu
    change ∀ n, ∃ t, eval t = u n at hu
    choose t ht using hu
    exact ⟨.mk (.inr i) t, congrArg (f i) (funext ht)⟩

/-- Add a selected subsequential limit as one more operation. Every sequence
in the resulting hull then has a convergent subsequence with limit in the hull. -/
private theorem compact_hull {X ι : Type} [TopologicalSpace X] [SeqCompactSpace X]
    [Countable ι] (a : ℕ → X) (f : ι → (ℕ → X) → X) :
    ∃ S : Set X, (∀ n, a n ∈ S) ∧ #S ≤ 𝔠 ∧ SeqCompactSpace S ∧
      ∀ i (u : ℕ → X), (∀ n, u n ∈ S) → f i u ∈ S := by
  choose b σ hσ hb using fun u : ℕ → X => SeqCompactSpace.tendsto_subseq u
  obtain ⟨S, ha, hcard, hS⟩ := operation_hull a (fun i : Option ι => i.elim b f)
  refine ⟨S, ha, hcard, ⟨?_⟩, fun i => hS (some i)⟩
  intro u _
  let v : ℕ → X := fun n => u n
  exact ⟨⟨b v, hS none v fun n => (u n).property⟩, Set.mem_univ _, σ v, hσ v,
    tendsto_subtype_rng.mpr (hb v)⟩

/-- Any sequence in a sequentially compact space lies in a sequentially
compact subspace of cardinality at most the continuum. -/
theorem small_space {X : Type} [TopologicalSpace X] [SeqCompactSpace X] (a : ℕ → X) :
    ∃ S : Set X, (∀ n, a n ∈ S) ∧ Cardinal.mk S ≤ Cardinal.continuum ∧ SeqCompactSpace S := by
  obtain ⟨S, ha, hcard, hcompact, _⟩ := compact_hull (ι := Empty) a Empty.elim
  exact ⟨S, ha, hcard, hcompact⟩

/-- The hull can also be required to be a subgroup, by including the operation
whose value on a sequence is its first term times the inverse of its second. -/
theorem small_group {X : Type} [Group X] [TopologicalSpace X] [SeqCompactSpace X] (a : ℕ → X) :
    ∃ S : Subgroup X, (∀ n, a n ∈ S) ∧ Cardinal.mk S ≤ Cardinal.continuum ∧ SeqCompactSpace S := by
  obtain ⟨S, ha, hcard, hcompact, hS⟩ :=
    compact_hull a (fun (_ : Unit) u => u 0 * (u 1)⁻¹)
  have hdiv : ∀ x ∈ S, ∀ y ∈ S, x * y⁻¹ ∈ S := by
    intro x hx y hy
    exact hS () (fun n => if n = 0 then x else y) fun n => by split <;> assumption
  exact ⟨Subgroup.ofDiv S ⟨a 0, ha 0⟩ hdiv, ha, hcard, hcompact⟩

/-- Restricting a sequentially compact hull to the closure of a countable
subset preserves sequential compactness and makes that subset dense. -/
private theorem restrict_hull {X : Type} [TopologicalSpace X] {S D : Set X}
    (hcard : #S ≤ 𝔠) (hcompact : SeqCompactSpace S) (hd : D.Countable) (hDS : D ⊆ S) :
    let T := S ∩ closure D
    Cardinal.mk T ≤ 𝔠 ∧ SeqCompactSpace T ∧ TopologicalSpace.SeparableSpace T := by
  refine ⟨(mk_le_mk_of_subset Set.inter_subset_left).trans hcard, ?_, ?_⟩
  · apply isSeqCompact_iff_seqCompactSpace.mp
    intro u hu
    obtain ⟨x, hx, φ, hφ, hlim⟩ :=
      (isSeqCompact_iff_seqCompactSpace.mpr hcompact) (x := u) fun n => (hu n).1
    have hclosed : x ∈ closure D :=
      isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => (hu (φ n)).2)
    exact ⟨x, ⟨hx, hclosed⟩, φ, hφ, hlim⟩
  · have hDT : D ⊆ S ∩ closure D := Set.subset_inter hDS subset_closure
    have : Countable D := hd.to_subtype
    exact TopologicalSpace.SeparableSpace.of_denseRange (Set.inclusion hDT)
      ((denseRange_inclusion_iff hDT).mpr Set.inter_subset_right)

/-- The sequence can be taken to have dense range in its small hull. -/
theorem dense_space {X : Type} [TopologicalSpace X] [SeqCompactSpace X] (a : ℕ → X) :
    ∃ S : Set X, (∀ n, a n ∈ S) ∧ Cardinal.mk S ≤ Cardinal.continuum ∧
      SeqCompactSpace S ∧ TopologicalSpace.SeparableSpace S := by
  obtain ⟨S, ha, hcard, hcompact⟩ := small_space a
  exact ⟨S ∩ closure (Set.range a), fun n => ⟨ha n, subset_closure (Set.mem_range_self n)⟩,
    restrict_hull hcard hcompact (Set.countable_range a) (Set.range_subset_iff.mpr ha)⟩

/-- In a topological group the subgroup generated by the sequence is countable,
and its topological closure is again a subgroup. Intersect it with the small hull. -/
theorem dense_group {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [SeqCompactSpace X] (a : ℕ → X) :
    ∃ S : Subgroup X, (∀ n, a n ∈ S) ∧ Cardinal.mk S ≤ Cardinal.continuum ∧
      SeqCompactSpace S ∧ TopologicalSpace.SeparableSpace S := by
  obtain ⟨S, ha, hcard, hcompact⟩ := small_group a
  let D := Subgroup.closure (Set.range a)
  have hDS : D ≤ S := (Subgroup.closure_le S).mpr (Set.range_subset_iff.mpr ha)
  have hd : (D : Set X).Countable := by
    unfold D
    rw [← FreeGroup.range_lift_eq_closure]
    exact Set.countable_range (FreeGroup.lift a)
  refine ⟨S ⊓ D.topologicalClosure, fun n => ⟨ha n, ?_⟩,
    restrict_hull (S := (S : Set X)) hcard hcompact hd hDS⟩
  exact D.le_topologicalClosure (Subgroup.subset_closure (Set.mem_range_self n))

end SeqProduct

namespace SeqProduct

open Cardinal Function Topology TopologicalSpace

/-- A continuous real function on a separable space is determined by countably many values. -/
private theorem real_functions (Y : Type) [TopologicalSpace Y] [SeparableSpace Y] :
    ∃ F : ℝ → C(Y, ℝ), Surjective F := by
  obtain ⟨d, hd, hdense⟩ := exists_countable_dense Y
  let restrict : C(Y, ℝ) → (d → ℝ) := fun f x => f x
  have inj : Injective restrict := by
    intro f g h
    exact DFunLike.coe_injective (hdense.denseRange_val.equalizer f.continuous g.continuous h)
  have bound : #C(Y, ℝ) ≤ #ℝ := calc
    Cardinal.mk C(Y, ℝ) ≤ #(d → ℝ) := mk_le_of_injective inj
    _ = 𝔠 ^ #d := by rw [← power_def, mk_real]
    _ ≤ 𝔠 ^ ℵ₀ := power_le_power_left continuum_ne_zero hd.le_aleph0
    _ = #ℝ := by rw [continuum_power_aleph0, mk_real]
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp bound
  exact ⟨invFun j, invFun_surjective j.injective⟩

/-- Every separable Tychonoff space embeds in a fixed product of continuum many real lines. -/
theorem cube_embedding (X : Type) [TopologicalSpace X] [T35Space X]
    [TopologicalSpace.SeparableSpace X] : ∃ e : X → (ℝ → ℝ), Topology.IsEmbedding e := by
  -- On the compactification, continuity and separation of points suffice for an embedding.
  let : SeparableSpace (StoneCech X) :=
    denseRange_stoneCechUnit.separableSpace continuous_stoneCechUnit
  obtain ⟨F, hF⟩ := real_functions (StoneCech X)
  let E : StoneCech X → ℝ → ℝ := fun x r => F r x
  have cont : Continuous E := continuous_pi fun r => (F r).continuous
  have inj : Injective E := by
    intro x y h
    by_contra hxy
    obtain ⟨f, hf, hne⟩ := separatesPoints_continuous_of_t35Space hxy
    obtain ⟨r, hr⟩ := hF ⟨f, hf⟩
    have eq : F r x = F r y := congrFun h r
    rw [hr] at eq
    exact hne eq
  exact ⟨E ∘ stoneCechUnit, (cont.isClosedEmbedding inj).isEmbedding.comp
    isEmbedding_stoneCechUnit⟩

end SeqProduct

/-! Coding small sequentially compact spaces and group structures. -/

open Cardinal Topology Set

namespace SeqProduct

abbrev Cube := ℝ → ℝ

abbrev ModelSpace := {S : Set Cube // Nonempty S ∧ Cardinal.mk S ≤ 𝔠 ∧ SeqCompactSpace S}
abbrev GroupOn (S : ModelSpace) :=
  {g : Group S.val // let _ : Group S.val := g; IsTopologicalGroup S.val}
abbrev SmallGroup := Σ S : ModelSpace, GroupOn S

private theorem cont_le : (𝔠 : Cardinal.{0}) ≤ 2 ^ 𝔠 := (cantor _).le

private theorem power_bound (a b : Cardinal.{0}) (ha : a ≤ 2 ^ 𝔠) (hb : b ≤ 𝔠) :
    a ^ b ≤ 2 ^ 𝔠 := by
  calc
    _ ≤ (2 ^ 𝔠) ^ b := power_le_power_right ha
    _ ≤ (2 ^ 𝔠) ^ 𝔠 := power_le_power_left (ne_of_gt (lt_of_lt_of_le continuum_pos cont_le)) hb
    _ = _ := by rw [← Cardinal.power_mul,continuum_mul_self]

theorem small_bound : Cardinal.mk ModelSpace ≤ 2 ^ 𝔠 := by
  have cube : Cardinal.mk Cube ≤ 2 ^ 𝔠 := by
    rw [mk_arrow, lift_id, mk_real]
    exact power_bound _ _ cont_le le_rfl
  let f (S : ModelSpace) : {s : Set Cube // Cardinal.mk s ≤ 𝔠} := ⟨S.val,S.property.2.1⟩
  refine (mk_le_of_injective (f := f) ?_).trans ((mk_bounded_set_le _ _).trans
    (power_bound _ _ (max_le cube (aleph0_le_continuum.trans cont_le)) le_rfl))
  intro x y he
  exact Subtype.ext (Subtype.mk.inj he)

private theorem group_bound (S : ModelSpace) : Cardinal.mk (GroupOn S) ≤ 2 ^ 𝔠 := by
  let f (g : GroupOn S) : S.val → S.val → S.val := g.val.mul
  refine (mk_le_of_injective (f := f) ?_).trans ?_
  · intro x y he
    exact Subtype.ext (Group.ext he)
  have h := S.property.2.1
  simp only [mk_arrow, lift_id]
  exact power_bound _ _ (power_bound _ _ (h.trans cont_le) h) h

theorem small_group_bound : Cardinal.mk SmallGroup ≤ 2 ^ 𝔠 := by
  rw [mk_sigma]
  calc
    _ ≤ Cardinal.sum (fun _ : ModelSpace => 2 ^ 𝔠) := Cardinal.sum_le_sum _ _ group_bound
    _ = Cardinal.mk ModelSpace * (2 ^ 𝔠) := Cardinal.sum_const' _ _
    _ ≤ (2 ^ 𝔠) * (2 ^ 𝔠) := mul_le_mul' small_bound le_rfl
    _ = 2 ^ 𝔠 := Cardinal.mul_eq_self (aleph0_le_continuum.trans cont_le)

theorem realized (X : Type) [TopologicalSpace X] [Nonempty X] [T35Space X] [SeqCompactSpace X]
    [TopologicalSpace.SeparableSpace X] (m : Cardinal.mk X ≤ 𝔠) :
    ∃ S : ModelSpace, Nonempty (S.val ≃ₜ X) := by
  obtain ⟨e,he⟩ := cube_embedding X
  have hc : IsSeqCompact (Set.range e) := by
    simpa only [Set.image_univ] using
      (isSeqCompact_univ_iff.mpr (inferInstance : SeqCompactSpace X)).image
        he.continuous.seqContinuous
  exact ⟨⟨Set.range e,Set.range_nonempty e |>.to_subtype,mk_range_le.trans m,
    isSeqCompact_iff_seqCompactSpace.mp hc⟩, ⟨he.toHomeomorph.symm⟩⟩

def GModel (i : SmallGroup) : Type := i.1.val

instance (i : SmallGroup) : TopologicalSpace (GModel i) := inferInstanceAs (TopologicalSpace i.1.val)
instance (i : SmallGroup) : Group (GModel i) := i.2.val
instance (i : SmallGroup) : IsTopologicalGroup (GModel i) := i.2.property
instance (i : SmallGroup) : T2Space (GModel i) := inferInstanceAs (T2Space i.1.val)
instance (i : SmallGroup) : SeqCompactSpace (GModel i) := i.1.property.2.2

theorem realized_group (X : Type) [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] [SeqCompactSpace X] [TopologicalSpace.SeparableSpace X]
    (m : Cardinal.mk X ≤ 𝔠) : ∃ i : SmallGroup, Nonempty (GModel i ≃ₜ* X) := by
  have : CompletelyRegularSpace X := CompletelyRegularSpace.of_exists_uniformSpace
    ⟨IsTopologicalGroup.rightUniformSpace X, rfl⟩
  have : T35Space X := T35Space.mk
  obtain ⟨S,⟨e⟩⟩ := realized X m
  let g : Group S.val := e.toEquiv.group
  let h : S.val ≃* X := e.toEquiv.mulEquiv
  have hg : IsTopologicalGroup S.val :=
    Topology.IsInducing.isTopologicalGroup h e.isInducing
  exact ⟨⟨S,g,hg⟩,⟨⟨h,e.continuous,e.symm.continuous⟩⟩⟩

/-- A split continuous surjection exhibits the target as a retract. -/
def Retracts (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ (r : Y → X) (s : X → Y), Continuous r ∧ Continuous s ∧ Function.LeftInverse r s

def GroupRetracts (X Y : Type) [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y] :
    Prop := ∃ (r : Y →ₜ* X) (s : X →ₜ* Y), Function.LeftInverse r s

theorem axis {ι : Type} {X : ι → Type} [∀ i, TopologicalSpace (X i)]
    (b : ∀ i, X i) (i : ι) : Retracts (X i) (supported b) := by
  classical
  have mem (x : X i) : Function.update b i x ∈ supported b := by
    refine (Set.countable_singleton i).mono ?_
    intro j hj
    by_contra hn
    exact hj (Function.update_of_ne hn x b)
  refine ⟨fun v => v.val i,fun x => ⟨_,mem x⟩,
    (continuous_apply i).comp continuous_subtype_val,?_,fun _ => Function.update_self ..⟩
  exact ((continuous_update i).comp (continuous_const.prodMk continuous_id)).subtype_mk mem

theorem group_axis {ι : Type} (X : ι → Type) [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    (i : ι) : GroupRetracts (X i) (sigmaGroup X) := by
  classical
  have mem (x : X i) : Function.update (1 : ∀ i, X i) i x ∈ sigmaGroup X := by
    refine (Set.countable_singleton i).mono ?_
    intro j hj
    by_contra hn
    exact hj (Function.update_of_ne hn x _)
  let r : sigmaGroup X →* X i :=
    { toFun := fun v => v.val i
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let s : X i →* sigmaGroup X :=
    { toFun := fun x => ⟨_, mem x⟩
      map_one' := by
        apply Subtype.ext
        exact Function.update_eq_self i (1 : ∀ i, X i)
      map_mul' := by
        intro x y
        apply Subtype.ext
        funext j
        by_cases h : j = i
        · subst j
          simp
        simp [Function.update_of_ne h] }
  exact ⟨⟨r,(continuous_apply i).comp continuous_subtype_val⟩,
    ⟨s,((continuous_update i).comp (continuous_const.prodMk continuous_id)).subtype_mk mem⟩,
    fun _ => Function.update_self ..⟩

theorem Retracts.transport {X A Y : Type} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace Y] (h : Retracts A Y) (e : A ≃ₜ X) : Retracts X Y := by
  obtain ⟨r,s,hr,hs,inv⟩ := h
  exact ⟨e ∘ r,s ∘ e.symm,e.continuous.comp hr,hs.comp e.symm.continuous,
    fun x => (congrArg e (inv (e.symm x))).trans (e.apply_symm_apply x)⟩

theorem GroupRetracts.transport {X A Y : Type} [Group X] [Group A] [Group Y]
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace Y]
    (h : GroupRetracts A Y) (e : A ≃ₜ* X) : GroupRetracts X Y := by
  obtain ⟨r,s,inv⟩ := h
  let f : A →ₜ* X := ⟨e.toMulEquiv.toMonoidHom,e.continuous_toFun⟩
  let g : X →ₜ* A := ⟨e.symm.toMulEquiv.toMonoidHom,e.symm.continuous_toFun⟩
  exact ⟨f.comp r,s.comp g,
    fun x => (congrArg e (inv (e.symm x))).trans (e.apply_symm_apply x)⟩

/-- Countable support costs only one countable power of the alphabet
of labelled coordinate values. No uniform cardinality assumption is needed. -/
theorem supported_bound {ι : Type} {X : ι → Type} (b : ∀ i, X i) :
    Cardinal.mk (supported b) ≤ max (Cardinal.mk (Σ i, X i)) ℵ₀ ^ ℵ₀ := by
  let code (x : supported b) : {s : Set (Σ i, X i) // Cardinal.mk s ≤ ℵ₀} :=
    ⟨(fun i => Sigma.mk i (x.val i)) '' {i | x.val i ≠ b i},
      le_aleph0_iff_set_countable.mpr (x.property.image _)⟩
  have pull (x y : supported b) (h : code x = code y) (i : ι) (hi : x.val i ≠ b i) :
      x.val i = y.val i := by
    have hx : Sigma.mk i (x.val i) ∈ (code y).val := by
      rw [← h]
      exact ⟨i,hi,rfl⟩
    obtain ⟨j,_,hj⟩ := hx
    have eq : j = i := congrArg Sigma.fst hj
    subst j
    exact (eq_of_heq (Sigma.mk.inj hj).2).symm
  refine (mk_le_of_injective (f := code) ?_).trans (mk_bounded_set_le _ _)
  intro x y h
  ext i
  by_cases hx : x.val i = b i
  · by_cases hy : y.val i = b i
    · exact hx.trans hy.symm
    · exact (pull y x h.symm i hy).symm
  exact pull x y h i hx

theorem size_bound {ι : Type} {X : ι → Type} (hi : Cardinal.mk ι ≤ 2 ^ 𝔠) (b : ∀ i, X i)
    (hX : ∀ i, Cardinal.mk (X i) ≤ 𝔠) : Cardinal.mk (supported b) ≤ 2 ^ 𝔠 := by
  have h : 𝔠 ≤ 2 ^ (𝔠 : Cardinal.{0}) := (cantor _).le
  have hσ : Cardinal.mk (Σ i, X i) ≤ 2 ^ 𝔠 := by
    calc
      _ = Cardinal.sum (fun i => Cardinal.mk (X i)) := mk_sigma X
      _ ≤ Cardinal.sum (fun _ : ι => 𝔠) := Cardinal.sum_le_sum _ _ hX
      _ = Cardinal.mk ι * 𝔠 := Cardinal.sum_const' _ _
      _ ≤ (2 ^ 𝔠) * (2 ^ 𝔠) := mul_le_mul' hi h
      _ = 2 ^ 𝔠 := Cardinal.mul_eq_self (aleph0_le_continuum.trans h)
  exact (supported_bound b).trans
    ((power_le_power_right (max_le hσ (aleph0_le_continuum.trans h))).trans_eq
      (by rw [← Cardinal.power_mul, continuum_mul_aleph0]))

/-- The same witness retracts onto every small nonempty separable member
of the class. The indexing type actually includes more than these. -/
theorem universal_space :
    ∃ (Y : Type) (_ : TopologicalSpace Y), T35Space Y ∧ SeqCompactSpace Y ∧
      Cardinal.mk Y ≤ 2 ^ 𝔠 ∧
      ∀ (X : Type) [TopologicalSpace X], Nonempty X → T35Space X → SeqCompactSpace X →
        TopologicalSpace.SeparableSpace X → Cardinal.mk X ≤ 𝔠 → Retracts X Y := by
  let b : ∀ S : ModelSpace, S.val := fun S => Classical.choice S.property.1
  refine ⟨supported b,inferInstance,inferInstance,
    supported_seq b (fun S => S.property.2.2),size_bound small_bound b
      (fun S => S.property.2.1),?_⟩
  intro X _ _ _ _ _ m
  obtain ⟨S,⟨e⟩⟩ := realized X m
  exact (axis b S).transport e

theorem universal_group :
    ∃ (Y : Type) (_ : Group Y) (_ : TopologicalSpace Y),
      IsTopologicalGroup Y ∧ T2Space Y ∧ SeqCompactSpace Y ∧ Cardinal.mk Y ≤ 2 ^ 𝔠 ∧
      ∀ (X : Type) [Group X] [TopologicalSpace X], IsTopologicalGroup X → T2Space X →
        SeqCompactSpace X → TopologicalSpace.SeparableSpace X →
          Cardinal.mk X ≤ 𝔠 → GroupRetracts X Y := by
  refine ⟨sigmaGroup GModel,inferInstance,inferInstance,inferInstance,inferInstance,
    sigmaGroup_seq GModel (fun _ => inferInstance),size_bound small_group_bound
      (1 : ∀ i, GModel i) (fun i => i.1.property.2.1),?_⟩
  intro X _ _ _ _ _ _ m
  obtain ⟨S,⟨e⟩⟩ := realized_group X m
  exact (group_axis GModel S).transport e

/-- Every sequence admits a limit along some member of the family.
The filter may depend on the sequence. No compactness property of the
family or of the filters is required for the comparison. -/
def Meets (F : Set (Filter ℕ)) (X : Type) [TopologicalSpace X] : Prop :=
  ∀ u : ℕ → X, ∃ p ∈ F, ∃ x, Tendsto u p (nhds x)

/-- The range of an arbitrary test sequence can be covered by a single
continuous image of the model. -/
def Lifts (Y X : Type) [TopologicalSpace Y] [TopologicalSpace X] : Prop :=
  ∀ u : ℕ → X, ∃ (f : Y → X) (v : ℕ → Y), Continuous f ∧ ∀ n, f (v n) = u n

theorem lift_subspace {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (u : ℕ → X) {S : Set X} (ha : ∀ n, u n ∈ S) (h : Retracts S Y) :
    ∃ (f : Y → X) (v : ℕ → Y), Continuous f ∧ ∀ n, f (v n) = u n := by
  obtain ⟨r,s,hr,_,inv⟩ := h
  exact ⟨fun y => (r y).val,fun n => s ⟨u n,ha n⟩,continuous_subtype_val.comp hr,
    fun n => congrArg Subtype.val (inv ⟨u n,ha n⟩)⟩

/-- Apply the chosen coordinate maps to a limit in the power.
One filter works on every coordinate at once. -/
theorem transfer {I Y : Type} [TopologicalSpace Y] {X : I → Type}
    [∀ i, TopologicalSpace (X i)] (h : ∀ i, Lifts Y (X i))
    {F : Set (Filter ℕ)} (hY : Meets F (I → Y)) : Meets F (∀ i, X i) := by
  intro u
  choose f v hf hv using fun i => h i (fun n => u n i)
  obtain ⟨p,hp,y,hy⟩ := hY (fun n i => v i n)
  refine ⟨p,hp,fun i => f i (y i),tendsto_pi_nhds.mpr fun i => ?_⟩
  exact ((hf i).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hy i)).congr'
    (Filter.Eventually.of_forall (hv i))

def all_spaces (I : Type) (F : Set (Filter ℕ)) : Prop :=
  ∀ (X : I → Type) [∀ i, TopologicalSpace (X i)],
    (∀ i, T35Space (X i)) → (∀ i, SeqCompactSpace (X i)) → Meets F (∀ i, X i)

def all_groups (I : Type) (F : Set (Filter ℕ)) : Prop :=
  ∀ (X : I → Type) [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)],
    (∀ i, IsTopologicalGroup (X i)) → (∀ i, T2Space (X i)) →
      (∀ i, SeqCompactSpace (X i)) → Meets F (∀ i, X i)

theorem space_model :
    ∃ (Y : Type) (_ : TopologicalSpace Y), T35Space Y ∧ SeqCompactSpace Y ∧
      Cardinal.mk Y ≤ 2 ^ 𝔠 ∧
      (∀ (X : Type) [TopologicalSpace X], Nonempty X → T35Space X → SeqCompactSpace X →
        TopologicalSpace.SeparableSpace X → Cardinal.mk X ≤ 𝔠 → Retracts X Y) ∧
      ∀ (I : Type) (F : Set (Filter ℕ)), Meets F (I → Y) ↔ all_spaces I F := by
  obtain ⟨Y,t,hY,hs,hm,hr⟩ := universal_space
  refine ⟨Y,t,hY,hs,hm,hr,fun I F => ⟨?_,fun h => h (fun _ => Y)
    (fun _ => hY) fun _ => hs⟩⟩
  intro h X _ hX hseq
  apply transfer _ h
  intro i u
  obtain ⟨S,ha,m,c,d⟩ := dense_space u
  exact lift_subspace u ha (hr S ⟨⟨_,ha 0⟩⟩ inferInstance c d m)

theorem group_model :
    ∃ (Y : Type) (_ : Group Y) (_ : TopologicalSpace Y), IsTopologicalGroup Y ∧
      T2Space Y ∧ SeqCompactSpace Y ∧ Cardinal.mk Y ≤ 2 ^ 𝔠 ∧
      (∀ (X : Type) [Group X] [TopologicalSpace X], IsTopologicalGroup X → T2Space X →
        SeqCompactSpace X → TopologicalSpace.SeparableSpace X →
          Cardinal.mk X ≤ 𝔠 → GroupRetracts X Y) ∧
      ∀ (I : Type) (F : Set (Filter ℕ)), Meets F (I → Y) ↔ all_groups I F := by
  obtain ⟨Y,g,t,hg,hY,hs,hm,hr⟩ := universal_group
  refine ⟨Y,g,t,hg,hY,hs,hm,hr,fun I F => ⟨?_,fun h => h (fun _ => Y)
    (fun _ => hg) (fun _ => hY) fun _ => hs⟩⟩
  intro h X _ _ ht hX hseq
  apply transfer _ h
  intro i u
  obtain ⟨S,ha,m,c,d⟩ := dense_group u
  obtain ⟨r,s,inv⟩ := hr S inferInstance inferInstance c d m
  exact lift_subspace u (S := (S : Set (X i))) ha
    ⟨r,s,r.continuous,s.continuous,inv⟩

end SeqProduct

namespace SeqProduct

open Cardinal Filter Set Topology TopologicalSpace
open scoped Classical

/-- The node recording the first n membership decisions of a set of naturals. -/
noncomputable def branch (a : Set ℕ) (n : ℕ) : ℕ × Finset ℕ :=
  (n, (Finset.range n).filter fun k => k ∈ a)

private theorem diverge {a b : Set ℕ} (hab : a ≠ b) :
    ∀ᶠ n in atTop, branch a n ≠ branch b n := by
  obtain ⟨k, hk⟩ := not_forall.mp (mt Set.ext hab)
  filter_upwards [eventually_gt_atTop k] with n hn he
  have hk' : k ∈ (branch a n).2 ↔ k ∈ (branch b n).2 := by rw [he]
  exact hk (by simpa [branch, hn] using hk')

-- The coordinates are precisely the branches in F. A node records which branches pass
-- through it, and a tip records a single branch, or no branch when a lies outside F.
private noncomputable def node (F : Set (Set ℕ)) (p : ℕ × Finset ℕ) (b : F) : Bool :=
  decide (p = branch b.val p.1)

private noncomputable def tip (F : Set (Set ℕ)) (a : Set ℕ) (b : F) : Bool :=
  decide (a = b.val)

private noncomputable def model (F : Set (Set ℕ)) : Set (F → Bool) :=
  range (node F) ∪ range (tip F)

private theorem anchor_mem (F : Set (Set ℕ)) : (fun _ : F => false) ∈ model F := by
  refine Or.inl ⟨(0, {0}), ?_⟩
  funext a
  simp [node, branch]

private theorem tendsto_tip (F : Set (Set ℕ)) (a : Set ℕ) :
    Tendsto (node F ∘ branch a) atTop (𝓝 (tip F a)) := by
  refine tendsto_pi_nhds.mpr fun b => tendsto_nhds_of_eventually_eq ?_
  change ∀ᶠ n in atTop, decide (branch a n = branch b.val n) = decide (a = b.val)
  by_cases h : a = b.val
  · simp [h]
  · filter_upwards [diverge h] with n hn using by simp [hn, h]

/-- Two distinct coordinates are simultaneously true at only finitely many nodes.
A sequence eventually avoiding each point eventually avoids all such nodes. -/
private theorem separate_coords {F : Set (Set ℕ)} {x : ℕ → F → Bool}
    (hx : ∀ n, x n ∈ model F) (avoid : ∀ w, ∀ᶠ n in atTop, x n ≠ w)
    {a b : F} (hab : a ≠ b) : ∀ᶠ n in atTop, x n a = true → x n b = false := by
  have hne : a.val ≠ b.val := fun he => hab (Subtype.ext he)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (diverge hne)
  have ev : ∀ᶠ n in atTop, ∀ k ∈ Finset.range N, x n ≠ node F (branch a.val k) :=
    (eventually_all_finset _).mpr fun k _ => avoid _
  filter_upwards [ev] with n hn ha
  refine Bool.eq_false_iff.mpr fun hb => ?_
  rcases hx n with ⟨p, hp⟩ | ⟨c, hc⟩
  · rw [← hp] at ha hb
    have hpa : p = branch a.val p.1 := of_decide_eq_true ha
    have hpb : p = branch b.val p.1 := of_decide_eq_true hb
    by_cases hk : p.1 < N
    · exact hn p.1 (Finset.mem_range.mpr hk) (hp.symm.trans (congrArg (node F) hpa))
    · exact hN _ (le_of_not_gt hk) (hpa.symm.trans hpb)
  · rw [← hc] at ha hb
    have hca : c = a.val := of_decide_eq_true ha
    have hcb : c = b.val := of_decide_eq_true hb
    exact hne (hca.symm.trans hcb)

private theorem model_seq (F : Set (Set ℕ)) : IsSeqCompact (model F) := by
  intro x hx
  by_cases hr : ∃ w, ∃ᶠ n in atTop, x n = w
  · obtain ⟨w, hw⟩ := hr
    obtain ⟨φ, hφ, he⟩ := extraction_of_frequently_atTop hw
    exact ⟨w, he 0 ▸ hx (φ 0), φ, hφ, tendsto_nhds_of_eventually_eq (.of_forall he)⟩
  have avoid : ∀ w, ∀ᶠ n in atTop, x n ≠ w :=
    fun w => not_frequently.mp fun h => hr ⟨w, h⟩
  by_cases ht : ∃ a : F, ∃ᶠ n in atTop, x n a = true
  · obtain ⟨a, ha⟩ := ht
    obtain ⟨φ, hφ, he⟩ := extraction_of_frequently_atTop ha
    refine ⟨tip F a.val, Or.inr (mem_range_self _), φ, hφ, tendsto_pi_nhds.mpr ?_⟩
    intro b
    apply tendsto_nhds_of_eventually_eq
    by_cases hab : a = b
    · subst b
      exact .of_forall fun n => by simpa [tip] using he n
    · have hne : a.val ≠ b.val := fun h => hab (Subtype.ext h)
      filter_upwards [hφ.tendsto_atTop.eventually (separate_coords hx avoid hab)] with n hn
      simpa [tip, hne, hab] using hn (he n)
  · refine ⟨_, anchor_mem F, id, strictMono_id, tendsto_pi_nhds.mpr ?_⟩
    intro b
    have hb : ¬∃ᶠ n in atTop, x n b = true := fun h => ht ⟨b, h⟩
    exact tendsto_nhds_of_eventually_eq ((not_frequently.mp hb).mono fun _ hn =>
      Bool.eq_false_iff.mpr hn)

/-- The convergences of a countable marked family to a fixed anchor can encode an arbitrary
family of branches, even in a separable sequentially compact Tychonoff space. -/
theorem branch_space (F : Set (Set ℕ)) :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ SeqCompactSpace X ∧
      TopologicalSpace.SeparableSpace X ∧ Cardinal.mk X ≤ Cardinal.continuum ∧
      ∃ (z : X) (u : ℕ × Finset ℕ → X), ∀ a : Set ℕ,
        Filter.Tendsto (u ∘ branch a) Filter.atTop (nhds z) ↔ a ∉ F := by
  let z : model F := ⟨_, anchor_mem F⟩
  let u : ℕ × Finset ℕ → model F := fun p => ⟨node F p, Or.inl (mem_range_self p)⟩
  let v : Set ℕ → model F := fun a => ⟨tip F a, Or.inr (mem_range_self a)⟩
  have hv : ∀ a, Tendsto (u ∘ branch a) atTop (𝓝 (v a)) :=
    fun a => IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr (tendsto_tip F a)
  refine ⟨model F, inferInstance, inferInstance,
    isSeqCompact_iff_seqCompactSpace.mp (model_seq F), ?_, ?_, z, u, ?_⟩
  · refine ⟨range u, countable_range u, ?_⟩
    rintro ⟨w, ⟨p, rfl⟩ | ⟨a, rfl⟩⟩
    · exact subset_closure (mem_range_self (f := u) p)
    · exact mem_closure_of_tendsto (hv a) (.of_forall fun n => mem_range_self (branch a n))
  · unfold model
    exact (mk_union_le _ _).trans ((add_le_add (countable_range _).le_aleph0
      (mk_range_le.trans_eq mk_set_nat)).trans_eq aleph0_add_continuum)
  · intro a
    constructor
    · intro ht ha
      have eq := congrFun (congrArg Subtype.val (tendsto_nhds_unique (hv a) ht)) ⟨a, ha⟩
      simp [v, z, tip] at eq
    · intro ha
      have eq : v a = z := by
        apply Subtype.ext
        funext b
        have hne : a ≠ b.val := fun h => ha (h.symm ▸ b.property)
        simp [v, z, tip, hne]
      rw [← eq]
      exact hv a

end SeqProduct

namespace SeqProduct

open Filter Topology

/-- Read off any prescribed set of branches by convergence to a marked point.
The section preserves and reflects convergence because it has a continuous left inverse. -/
theorem retract_lower {Y : Type} [TopologicalSpace Y]
    (h : ∀ (X : Type) [TopologicalSpace X], Nonempty X → T35Space X → SeqCompactSpace X →
      TopologicalSpace.SeparableSpace X → Cardinal.mk X ≤ 𝔠 → Retracts X Y) :
    2 ^ 𝔠 ≤ Cardinal.mk Y ^ ℵ₀ := by
  let I := Option (ℕ × Finset ℕ)
  let readCode (v : I → Y) : Set (Set ℕ) :=
    {a | ¬ Tendsto (fun n => v (some (branch a n))) atTop (𝓝 (v none))}
  have onto : Function.Surjective readCode := by
    intro F
    obtain ⟨X,t,ht,hs,hd,hm,z,u,hu⟩ := branch_space F
    obtain ⟨r,s,hr,hc,inv⟩ := h X ⟨z⟩ ht hs hd hm
    refine ⟨fun i => s (i.elim z u), Set.ext fun a => ?_⟩
    change (¬ Tendsto (s ∘ (u ∘ branch a)) atTop (𝓝 (s z))) ↔ _
    have eq : Tendsto (s ∘ (u ∘ branch a)) atTop (𝓝 (s z)) ↔
        Tendsto (u ∘ branch a) atTop (𝓝 z) := by
      refine ⟨fun hx => ?_, fun hx => hc.continuousAt.tendsto.comp hx⟩
      simpa only [← Function.comp_assoc r s, inv.id, Function.id_comp,
        inv z] using hr.continuousAt.tendsto.comp hx
    rw [eq, hu a, not_not]
  have hi : Cardinal.mk I = ℵ₀ := mk_eq_aleph0 _
  simpa only [mk_set, mk_nat, two_power_aleph0, ← power_def, hi] using mk_le_of_surjective onto

end SeqProduct

theorem Conjectures.BookProblems.SequentialProductTests : (by
  classical
  let q (F : Set (Filter ℕ)) (X : Type) [TopologicalSpace X] : Prop :=
    ∀ u : ℕ → X, ∃ p ∈ F, ∃ x, Filter.Tendsto u p (nhds x)
  let covers (Y : Type) [TopologicalSpace Y] : Prop :=
    ∀ (X : Type) [TopologicalSpace X], Nonempty X → T35Space X → SeqCompactSpace X →
      TopologicalSpace.SeparableSpace X → Cardinal.mk X ≤ Cardinal.continuum →
        ∃ (r : Y → X) (s : X → Y), Continuous r ∧ Continuous s ∧ Function.LeftInverse r s
  exact
    (∃ (Y : Type) (_ : TopologicalSpace Y), T35Space Y ∧ SeqCompactSpace Y ∧
      Cardinal.mk Y ≤ 2 ^ Cardinal.continuum ∧ covers Y ∧
      ∀ (I : Type) (F : Set (Filter ℕ)), q F (I → Y) ↔
        (∀ (X : I → Type) [∀ i, TopologicalSpace (X i)],
          (∀ i, T35Space (X i)) → (∀ i, SeqCompactSpace (X i)) → q F (∀ i, X i))) ∧
    (∀ (Y : Type) [TopologicalSpace Y], covers Y →
      2 ^ Cardinal.continuum ≤ Cardinal.mk Y ^ Cardinal.aleph0) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsTopologicalGroup G ∧
      T2Space G ∧ SeqCompactSpace G ∧ Cardinal.mk G ≤ 2 ^ Cardinal.continuum ∧
      (∀ (X : Type) [Group X] [TopologicalSpace X], IsTopologicalGroup X → T2Space X →
        SeqCompactSpace X → TopologicalSpace.SeparableSpace X →
        Cardinal.mk X ≤ Cardinal.continuum →
          ∃ (r : G →ₜ* X) (s : X →ₜ* G), Function.LeftInverse r s) ∧
      ∀ (I : Type) (F : Set (Filter ℕ)), q F (I → G) ↔
        (∀ (X : I → Type) [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)],
          (∀ i, IsTopologicalGroup (X i)) → (∀ i, T2Space (X i)) →
            (∀ i, SeqCompactSpace (X i)) → q F (∀ i, X i)))) := by
  exact ⟨SeqProduct.space_model, fun _ _ h => SeqProduct.retract_lower h, SeqProduct.group_model⟩
