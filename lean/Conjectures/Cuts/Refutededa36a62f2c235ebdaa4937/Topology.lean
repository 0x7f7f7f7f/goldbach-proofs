import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Core

/-
SPDX-License-Identifier: Apache-2.0
The ambient space retracts from a vector-valued function space. We use the
closed-set stratification of Ishiki and spell out its transfer to subspaces.
-/
namespace SepDims359
open Set Topology TopologicalSpace
open Ishiki Ishiki.M1M3 CountableTopologyNetworks CompactTestNetworks

def Strat (X : Type) [TopologicalSpace X] : Prop :=
  T1Space X ∧ ∃ U : Set X → ℕ → Set X,
    (∀ H, IsClosed H → (∀ n, IsOpen (U H n)) ∧ Antitone (U H) ∧
      H = (⋂ n, U H n) ∧ H = (⋂ n, closure (U H n))) ∧
    ∀ H K, IsClosed H → IsClosed K → H ⊆ K → ∀ n, U H n ⊆ U K n

def IndBound : ℕ → (X : Type) → [TopologicalSpace X] → Prop := fun n =>
  Nat.rec (motive := fun _ => (X : Type) → [TopologicalSpace X] → Prop)
    (fun X [TopologicalSpace X] => IsEmpty X)
    (fun _ prev X [TopologicalSpace X] => ∀ F U : Set X, IsClosed F → IsOpen U → F ⊆ U →
      ∃ V : Set X, IsOpen V ∧ F ⊆ V ∧ closure V ⊆ U ∧ prev (frontier V)) n

private abbrev Target := C(Pt,ℝ × ℝ)
private def embed (z : ℝ × MapR) : Target :=
  (ContinuousMap.const Pt z.1).prodMk z.2

private def retract (f : Target) : ℝ × MapR :=
  ((f (fun _ => 0)).1,ContinuousMap.snd.comp f)

private theorem cont_retract : Continuous retract :=
  (continuous_fst.comp (continuous_eval_const _)).prodMk ContinuousMap.snd.continuous_postcomp

private theorem retract_embed : Function.LeftInverse retract embed := fun _ => rfl

private theorem closed_strat {X : Type} [t : TopologicalSpace X]
    {e : X → Target} (he : IsEmbedding e) : Nonempty (ClosedStratification t) := by
  obtain ⟨S⟩ := stratification (Y := Pt) (E := ℝ × ℝ)
  let K (H : Set X) := closure (e '' H)
  let U n (H : Set X) := e ⁻¹' S.neigh n (K H)
  refine ⟨⟨U, fun n _ _ => (S.open_neigh n _ isClosed_closure).preimage he.continuous,
    fun n _ _ _ hx => S.contains n _ isClosed_closure (subset_closure (mem_image_of_mem _ hx)),
    fun n _ _ _ _ sub => preimage_mono (S.mono n _ _ isClosed_closure isClosed_closure
      (closure_mono (image_mono sub))),
    fun n _ _ => preimage_mono (S.decreasing n _ isClosed_closure), ?_⟩⟩
  intro H hc
  apply Subset.antisymm
  · intro x hx
    rw [← hc.closure_eq, he.closure_eq_preimage_closure_image]
    change e x ∈ K H
    rw [← S.separates (K H) isClosed_closure]
    exact mem_iInter.mpr fun n => (he.continuous.closure_preimage_subset _)
      (mem_iInter.mp hx n)
  · exact fun x hx => mem_iInter.mpr fun n => subset_closure
      (show x ∈ U n H from S.contains n _ isClosed_closure
        (subset_closure (mem_image_of_mem _ hx)))

namespace Coloring

variable (D : Coloring)

theorem network : Nonempty (Network D.space) := by
  obtain ⟨N⟩ := compact_open_network (Y := Pt) (E := ℝ × ℝ)
  exact ⟨restrict (CountableTopologyNetworks.map N retract cont_retract
    retract_embed.surjective) D.space⟩

theorem separable_space : SeparableSpace D.space := by
  obtain ⟨N⟩ := D.network
  exact separable N

theorem stratifiable : Strat D.space := by
  have emb : IsEmbedding embed :=
    retract_embed.isEmbedding cont_retract ContinuousMap.continuous_prodMk_const
  obtain ⟨S⟩ := closed_strat (emb.comp (IsEmbedding.subtypeVal (p := fun x => x ∈ D.space)))
  refine ⟨inferInstance, fun H n => S.neigh n H,?_,
    fun H K hc kc hk n => S.mono n H K hc kc hk⟩
  intro H hc
  refine ⟨fun n => S.open_neigh n H hc,
    antitone_nat_of_succ_le (fun n => S.decreasing n H hc),?_,(S.separates H hc).symm⟩
  exact Subset.antisymm (subset_iInter fun n => S.contains n H hc)
    ((iInter_mono fun _ => subset_closure).trans (S.separates H hc).subset)

private theorem normal_of_strat {X : Type} [TopologicalSpace X] (h : Strat X) : NormalSpace X := by
  obtain ⟨_,U,hU,_⟩ := h
  let W (A B : Set X) := ⋃ n, (U A n \ closure (U B n))
  have o {A : Set X} (B : Set X) (ca : IsClosed A) : IsOpen (W A B) :=
    isOpen_iUnion fun n => ((hU _ ca).1 n).sdiff isClosed_closure
  have s {A B : Set X} (ca : IsClosed A) (cb : IsClosed B) (d : Disjoint A B) :
      A ⊆ W A B := by
    intro x hx
    have hb := disjoint_left.mp d hx
    rw [(hU B cb).2.2.2,mem_iInter] at hb
    obtain ⟨n,hn⟩ := not_forall.mp hb
    exact mem_iUnion.mpr ⟨n,mem_iInter.mp ((hU A ca).2.2.1 ▸ hx : x ∈ ⋂ n, U A n) n,hn⟩
  constructor
  intro A B ca cb d
  refine ⟨W A B,W B A,o _ ca,o _ cb,s ca cb d,s cb ca d.symm,disjoint_left.mpr ?_⟩
  intro x ha hb
  obtain ⟨n,an,bn⟩ := mem_iUnion.mp ha
  obtain ⟨m,bm,am⟩ := mem_iUnion.mp hb
  rcases le_total n m with hn|hm
  · exact bn (subset_closure ((hU B cb).2.1 hn bm))
  · exact am (subset_closure ((hU A ca).2.1 hm an))

theorem normal : NormalSpace D.space := normal_of_strat D.stratifiable

end Coloring
end SepDims359
