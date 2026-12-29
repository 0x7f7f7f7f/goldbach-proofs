import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Quadrics

noncomputable section
open scoped Classical
namespace ACG

variable {A K X : Type} [Field K] {N : A → A → Prop} {b : A → ℕ} {q : A → X → K}

private theorem dual_at {ι : Type} {g : ι → X → K} (hg : LinearIndependent K g) (i : ι) :
    ∃ p : Module.Dual K (X → K), p (g i) = 1 ∧ ∀ j, i ≠ j → p (g j) = 0 := by
  obtain ⟨D, hD⟩ := hg.repr.exists_extend
  have he (j : ι) : D (g j) = Finsupp.single j 1 := by
    let x : Submodule.span K (Set.range g) := ⟨g j, Submodule.subset_span ⟨j, rfl⟩⟩
    exact (LinearMap.congr_fun hD x).trans (hg.repr_eq_single j x rfl)
  refine ⟨(Finsupp.lapply i).comp D, ?_, ?_⟩
  · rw [LinearMap.comp_apply, he, Finsupp.lapply_apply, Finsupp.single_eq_same]
  · intro j h
    rw [LinearMap.comp_apply, he, Finsupp.lapply_apply, Finsupp.single_eq_of_ne h]

theorem get_projections (hb : BasisOK N b q) : ∃ d, Projections N b q d := by
  have main (u : List A) : ∃ p : Module.Dual K (X → K), standard N u →
      p (mon q u) = 1 ∧ ∀ v, standard N v → u.length = v.length → u ≠ v → p (mon q v) = 0 := by
    by_cases hu : standard N u
    · obtain ⟨p, h1, h0⟩ := dual_at (hb.1 u.length) ⟨u, rfl, hu⟩
      refine ⟨p, fun _ => ⟨h1, ?_⟩⟩
      intro v hv hl hne
      exact h0 ⟨v, hl.symm, hv⟩ (fun h => hne (congrArg Subtype.val h))
    · exact ⟨0, fun h => (hu h).elim⟩
  choose d hd using main
  refine ⟨d, fun u hu => (hd u hu).1, fun u v hu => (hd u hu).2 v, ?_⟩
  intro u v hu hl hne
  by_contra h
  apply hne
  apply LinearMap.mem_ker.mp
  refine (Submodule.span_le.mpr ?_) (hb.2 v)
  rintro _ ⟨w, hw, hs, hc, rfl⟩
  exact LinearMap.mem_ker.mpr ((hd u hu).2 w hs (hl.trans hw.symm) (by
    rintro rfl
    exact h hc))

variable [Fintype A] {d : List A → Module.Dual K (X → K)}

private def pairMap (N : A → A → Prop) (q : A → X → K)
    (d : List A → Module.Dual K (X → K)) : Module.End K (X → K) :=
  ∑ i, ∑ j, if N i j then (d [i,j]).smulRight (mon q [i,j]) else 0

private theorem pairMap_apply (N : A → A → Prop) (q : A → X → K)
    (d : List A → Module.Dual K (X → K)) (g : X → K) :
    pairMap N q d g = ∑ i, ∑ j, if N i j then d [i,j] g • mon q [i,j] else 0 := by
  simp only [pairMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split <;> rfl

private theorem pairMap_standard (hd : Projections N b q d) {x y : A} (hxy : N x y) :
    pairMap N q d (mon q [x,y]) = mon q [x,y] := by
  have hs : standard N [x,y] := List.isChain_pair.mpr hxy
  have hz (i j : A) (hne : [i,j] ≠ [x,y]) :
      (if N i j then d [i,j] (mon q [x,y]) • mon q [i,j] else 0) = 0 := by
    split
    · next h => rw [hd.2.1 _ _ (List.isChain_pair.mpr h) hs rfl hne, zero_smul]
    · rfl
  rw [pairMap_apply, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · rw [Finset.sum_eq_single_of_mem y (Finset.mem_univ y)]
    · simp only [hxy, ite_true, hd.1 _ hs, one_smul]
    · exact fun j _ hj => hz x j (by simp [hj])
  · exact fun i _ hi => Finset.sum_eq_zero fun j _ => hz i j (by simp [hi])

private theorem pairMap_pair (hb : BasisOK N b q) (hd : Projections N b q d) (x y : A) :
    pairMap N q d (mon q [x,y]) = mon q [x,y] := by
  refine LinearMap.eqOn_span (g := LinearMap.id) ?_ (hb.2 [x,y])
  rintro _ ⟨w, hw, hs, _, rfl⟩
  obtain ⟨i, j, rfl⟩ := List.length_eq_two.mp hw
  exact pairMap_standard hd (List.isChain_pair.mp hs)

theorem pair_expand (hb : BasisOK N b q) (hd : Projections N b q d) (x y : A) :
    mon q [x,y] = ∑ i, ∑ j, if N i j then d [i,j] (mon q [x,y]) • mon q [i,j] else 0 := by
  rw [← pairMap_apply, pairMap_pair hb hd]

theorem form_expand (hb : BasisOK N b q) (hd : Projections N b q d) (f : List A → K)
    (l t : List A) :
    formAt q f l t = ∑ i, ∑ j, if N i j then row q d f l i j t • mon q [i,j] else 0 := by
  unfold row
  rw [← pairMap_apply]
  simp only [formAt, map_sum, map_smul, pairMap_pair hb hd]

theorem rows_good (hb : BasisOK N b q) (hd : Projections N b q d) {f : List A → K}
    (h : ∀ l i j r, N i j → row q d f l i j r = 0) : good q f := by
  intro l r
  rw [form_expand hb hd]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split
  · next hij => rw [h l i j r hij, zero_smul]
  · rfl

end ACG
