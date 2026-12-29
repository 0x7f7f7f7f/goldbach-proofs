import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Quadrics
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.LinearRank

noncomputable section
open scoped Classical
namespace ACG
namespace StraightSpan

variable {A K X : Type} [Field K] {N : A → A → Prop} {b : A → ℕ} {q : A → X → K}

private def target (N : A → A → Prop) (b : A → ℕ) (q : A → X → K) (w : List A) :
    Submodule K (X → K) :=
  Submodule.span K {f | ∃ u : List A, u.length = w.length ∧ standard N u ∧
    (costW b w < costW b u ∨ w.Perm u) ∧ f = mon q u}

private theorem target_mono {w v : List A} (hl : w.length = v.length)
    (hc : costW b w < costW b v) : target N b q v ≤ target N b q w := by
  apply Submodule.span_mono
  rintro _ ⟨u, hu, hs, h, rfl⟩
  refine ⟨u, hu.trans hl.symm, hs, .inl ?_, rfl⟩
  rcases h with h | h
  · exact hc.trans h
  · exact lt_of_lt_of_eq hc (h.map b).sum_eq

private theorem mon_perm (q : A → X → K) {w v : List A} (h : w.Perm v) :
    mon q w = mon q v :=
  funext fun x => (h.map (fun i => q i x)).prod_eq

/-- Multiplication by the outer factors carries a two-letter relation
to a relation in any fixed surrounding word. -/
private theorem apply_pair (hs : Straighten N b q) (l t : List A) {i j : A}
    (hij : ¬ N i j) (hji : ¬ N j i) (M : Submodule K (X → K))
    (hu : ∀ u v, b i + b j < b u + b v → mon q (l ++ u :: v :: t) ∈ M) :
    mon q (l ++ i :: j :: t) ∈ M := by
  let L := LinearMap.mulLeft K (mon q l * mon q t)
  have hL (u v : A) : L (mon q [u,v]) = mon q (l ++ u :: v :: t) := by
    funext x
    simp only [L, LinearMap.mulLeft_apply, Pi.mul_apply, mon, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, List.map_nil, List.prod_nil]
    ring
  have hin : Submodule.span K {f | ∃ u v : A, b i + b j < b u + b v ∧ f = mon q [u,v]} ≤
      M.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, v, h, rfl⟩
    change L (mon q [u,v]) ∈ M
    rw [hL]
    exact hu u v h
  rw [← hL]
  exact hin (hs i j hij hji)

variable [Fintype A]

private def deficit (b : A → ℕ) (w : List A) : ℕ :=
  w.length * Finset.univ.sup b - costW b w

private theorem cost_bound (b : A → ℕ) (w : List A) :
    costW b w ≤ w.length * Finset.univ.sup b := by
  induction w with
  | nil => simp [costW]
  | cons i w ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (Finset.le_sup (Finset.mem_univ i)) ih

private theorem deficit_lt {w v : List A} (hl : w.length = v.length)
    (hc : costW b w < costW b v) : deficit b v < deficit b w := by
  unfold deficit
  rw [hl]
  exact Nat.sub_lt_sub_left (hc.trans_le (cost_bound b v)) hc

variable [DecidableEq A]

/-- Adjacent swaps of reversed comparable letters terminate. A remaining
obstruction to being standard is then an incomparable pair. -/
private theorem sort_or_pair (hp : Poset N) (w : List A) :
    ∃ v, w.Perm v ∧ (standard N v ∨
      ∃ l i j t, v = l ++ i :: j :: t ∧ ¬ N i j ∧ ¬ N j i) := by
  have hr : Poset (fun a b => N b a) :=
    ⟨fun h k => hp.trans k h, fun h k => hp.antisymm k h⟩
  obtain ⟨r, hrank⟩ := linear_rank hr
  induction w using WellFounded.induction (measure r).wf with
  | h w ih =>
    by_cases hs : standard N w
    · exact ⟨w, .refl _, .inl hs⟩
    rw [standard, List.isChain_iff_forall_rel_of_append_cons_cons] at hs
    push Not at hs
    obtain ⟨i, j, l, t, he, hij⟩ := hs
    subst w
    by_cases hji : N j i
    · have hne : i ≠ j := fun he => hij (he ▸ hji)
      obtain ⟨v, hv, h⟩ := ih _ (hrank l i j t hji hne)
      exact ⟨v, ((List.Perm.swap j i t).append_left l).trans hv, h⟩
    · exact ⟨_, .refl _, .inr ⟨l, i, j, t, rfl, hij, hji⟩⟩

private theorem span_word (hp : Poset N) (hs : Straighten N b q) (w : List A) :
    mon q w ∈ target N b q w := by
  induction w using WellFounded.induction (measure (deficit b)).wf with
  | h w ih =>
    obtain ⟨v, hv, h | ⟨l, i, j, t, rfl, hij, hji⟩⟩ := sort_or_pair hp w
    · exact Submodule.subset_span ⟨v, hv.length_eq.symm, h, .inr hv, mon_perm q hv⟩
    · rw [mon_perm q hv]
      refine apply_pair hs l t hij hji _ ?_
      intro u v huv
      have hl : w.length = (l ++ u :: v :: t).length := by
        rw [hv.length_eq]
        simp
      have hc : costW b w < costW b (l ++ u :: v :: t) := by
        unfold costW
        rw [(hv.map b).sum_eq]
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        omega
      exact target_mono hl hc (ih _ (deficit_lt hl hc))

end StraightSpan

theorem basis_ok {A K X : Type} [Fintype A] [DecidableEq A] [Field K]
    {N : A → A → Prop} {b : A → ℕ} {q : A → X → K} (hp : Poset N)
    (hi : ∀ n, LinearIndependent K (fun w : standards N n => mon q w.val))
    (hs : Straighten N b q) : BasisOK N b q :=
  ⟨hi, StraightSpan.span_word hp hs⟩

end ACG
