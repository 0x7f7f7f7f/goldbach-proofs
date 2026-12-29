import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Spectator
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Membership
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Missing
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.LinearRank

noncomputable section
open scoped Classical
namespace ACG
open Module

namespace Spectator

private theorem compare {K V E : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {C G T : Submodule K V} [FiniteDimensional K C] [FiniteDimensional K G]
    (d : G →ₗ[K] V) (r : C →ₗ[K] E)
    (ht : ∀ t ∈ T, ∃ f : G, d f = 0 ∧ f.val = t)
    (hc : ∀ g : C, r g = 0 → ∃ f : G, d f = g.val) :
    finrank K C + finrank K T ≤ finrank K G + finrank K E := by
  have hT : T ≤ (LinearMap.ker d).map G.subtype := by
    intro t h
    obtain ⟨f, hf, he⟩ := ht t h
    exact Submodule.mem_map.mpr ⟨f, LinearMap.mem_ker.mpr hf, he⟩
  have hC : (LinearMap.ker r).map C.subtype ≤ LinearMap.range d := by
    rintro _ ⟨g, hg, rfl⟩
    exact LinearMap.mem_range.mpr (hc g (LinearMap.mem_ker.mp hg))
  have h₁ := (Submodule.finrank_mono hT).trans (Submodule.finrank_map_le _ _)
  have h₂ := (Submodule.equivMapOfInjective C.subtype C.injective_subtype
    (LinearMap.ker r)).finrank_eq.trans_le (Submodule.finrank_mono hC)
  have h₃ := (LinearMap.range r).finrank_le
  have h₄ := d.finrank_range_add_finrank_ker
  have h₅ := r.finrank_range_add_finrank_ker
  omega

variable {A : Type} (K : Type) [Field K] {N : A → A → Prop} {n : ℕ}

private def differential (N : A → A → Prop) (n : ℕ) :
    GraphFns K N n →ₗ[K] (List A → K) where
  toFun f := del K n f.val
  map_add' f g := by
    funext w
    simp only [del, Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' c f := by
    funext w
    simp only [del, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private theorem trace_zero (f : List A → K) (hf : f ∈ GraphTrace K N n) :
    ∃ v : GraphFns K N n, differential K N n v = 0 ∧ v.val = f := by
  obtain ⟨hd, hg, hs⟩ := mem_graphTrace.mp hf
  refine ⟨⟨f, mem_graphFns.mpr ⟨hd, hg⟩⟩, ?_, rfl⟩
  funext w
  exact sub_eq_zero.mpr (hs w)

variable [DecidableEq A] [Fintype A] {S : Finset A}

private def record (hu : universal N S) (hn : 0 < n) :
    Cocycle K N (n + 1) →ₗ[K]
      (↥(Sᶜ) → GraphTrace K N n) × (A → Missing N S n → K) where
  toFun g := (fun y => ⟨fun w => g.val (y.val :: w), by
    obtain ⟨hd, ht, hc⟩ := mem_cocycle.mp g.property
    exact mem_graphTrace.mpr
      (closed_at_spectator hu (Finset.mem_compl.mp y.property) hn hd ht hc)⟩,
    fun a w => g.val (a :: w.val))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem record_zero [CharZero K] (hp : Poset N) (hconn : connected N S)
    (hu : universal N S) (hs : 3 ≤ S.card) (hn : 2 ≤ n)
    (g : Cocycle K N (n + 1)) (he : record K hu (show 0 < n by omega) g = 0) :
    ∃ f : GraphFns K N (n + 1), differential K N (n + 1) f = g.val := by
  obtain ⟨hd, ht, hc⟩ := mem_cocycle.mp g.property
  have hz (y : A) (hy : y ∉ S) (w : List A) : g.val (y :: w) = 0 :=
    congrArg (fun r => (r.1 ⟨y, Finset.mem_compl.mpr hy⟩).val w) he
  have hmiss (a : A) (w : List A) (hw : w.length = n)
      (hum : ¬ S ⊆ w.toFinset) (hnm : normal N w) : g.val (a :: w) = 0 :=
    congrArg (fun r => r.2 a ⟨w, hw, hum, hnm⟩) he
  have hfull (v : List A) (hv : g.val v ≠ 0) : S ⊆ v.toFinset := by
    have hl := hd v hv
    cases v with
    | nil => simp at hl
    | cons a w =>
      have hw : w.length = n := by simpa using hl
      have hs' : S ⊆ w.toFinset := by
        by_contra h
        exact hv (graph_missing_zero hp (ht a) (hmiss a) w hw h)
      rw [List.toFinset_cons]
      exact hs'.trans (Finset.subset_insert _ _)
  obtain ⟨f, _, hf, hg, he'⟩ :=
    spectator_exact hp hconn hu hs (by omega) hfull hd ht hc hz
  exact ⟨⟨f, mem_graphFns.mpr ⟨hf, hg⟩⟩, he'⟩

end Spectator

open Spectator

theorem cocycle_bound {A : Type} [DecidableEq A] [Fintype A] (K : Type) [Field K]
    [CharZero K] {N : A → A → Prop} {S : Finset A} (hgr : GrowthData N S)
    {n : ℕ} (hn : 2 ≤ n) :
    finrank K (Cocycle K N (n + 1)) + finrank K (GraphTrace K N (n + 1)) ≤
      finrank K (GraphFns K N (n + 1)) + Sᶜ.card * finrank K (GraphTrace K N n) +
        Fintype.card A * missN N S n := by
  obtain ⟨hp, hconn, hu, hs, _⟩ := hgr
  have he := Spectator.compare (differential K N (n + 1))
    (record K hu (show 0 < n by omega)) (trace_zero K)
    (record_zero K hp hconn hu hs hn)
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype] at he
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
    Module.finrank_pi, missing_card, add_assoc] using he

end ACG
