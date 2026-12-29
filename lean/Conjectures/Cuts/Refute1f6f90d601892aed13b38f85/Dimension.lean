import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Core

/-
SPDX-License-Identifier: Apache-2.0
On each compact test set there are common omitted values densely in the range.
-/

namespace M0356
open Set TopologicalSpace Topology Filter
open Ishiki.M1M3 CountableTopologyNetworks CompactOpenPairTests CompactTestNetworks

namespace Palette

variable (A : Palette)

theorem continuous_read (x : Pt) : Continuous (fun f : A.space => f.val x) :=
  (continuous_eval_const x).comp continuous_subtype_val

def window (K : Set Pt) (l r : ℝ) : Set A.space :=
  {f | MapsTo f.val K (Ioo l r)}

theorem clopen_window {K : Set Pt} (compact : IsCompact K) {l r : ℝ}
    (left : ∀ p ∈ K, ¬ A.ok p l) (right : ∀ p ∈ K, ¬ A.ok p r) :
    IsClopen (A.window K l r) := by
  refine ⟨?_, (ContinuousMap.isOpen_setOfPred_mapsTo compact (isOpen_Ioo (a := l) (b := r))).preimage
    (continuous_subtype_val (p := fun f : MapR => f ∈ A.space))⟩
  have eq : A.window K l r =
      ⋂ x ∈ K, (fun f : A.space => f.val x) ⁻¹' (Icc l r) := by
    ext f
    simp only [mem_iInter, mem_preimage]
    constructor
    · intro h x hx
      exact Ioo_subset_Icc_self (h hx)
    · intro h x hx
      have hl : l ≠ f.val x := fun e => left x hx (e.symm ▸ f.property x)
      have hr : f.val x ≠ r := fun e => right x hx (e ▸ f.property x)
      exact ⟨lt_of_le_of_ne (h x hx).1 hl, lt_of_le_of_ne (h x hx).2 hr⟩
  rw [eq]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_Icc.preimage (A.continuous_read x)

theorem small_window (f : A.space) {K : Set Pt} (compact : IsCompact K) {ε : ℝ}
    (ep : 0 < ε) (p : K) :
    ∃ W : Set Pt, IsOpen W ∧ p.val ∈ W ∧
      ∃ V : Set A.space, IsClopen V ∧ f ∈ V ∧
        ∀ g ∈ V, ∀ q ∈ K, q ∈ W → dist (g.val q) (f.val q) < ε := by
  let a := f.val p.val
  obtain ⟨l, ⟨ll,lu⟩, left⟩ := A.gap K compact (a-ε/2) a (by linarith)
  obtain ⟨r, ⟨rl,ru⟩, right⟩ := A.gap K compact a (a+ε/2) (by linarith)
  let W := f.val ⁻¹' Ioo l r
  let L := K ∩ (f.val ⁻¹' Icc l r)
  have cl : IsCompact L := compact.inter_right (isClosed_Icc.preimage f.val.continuous)
  refine ⟨W, isOpen_Ioo.preimage f.val.continuous, ⟨lu,rl⟩, A.window L l r,
    A.clopen_window cl (fun x hx => left x hx.1) (fun x hx => right x hx.1), ?_, ?_⟩
  · intro q hq
    have hl : l ≠ f.val q := fun e => left q hq.1 (e.symm ▸ f.property q)
    have hr : f.val q ≠ r := fun e => right q hq.1 (e ▸ f.property q)
    exact ⟨lt_of_le_of_ne hq.2.1 hl, lt_of_le_of_ne hq.2.2 hr⟩
  · intro g hg q hq hW
    have hgq := hg (show q ∈ L from ⟨hq,Ioo_subset_Icc_self hW⟩)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hgq.1,hgq.2,hW.1,hW.2]

theorem clopen_base : ∀ U : Set A.space, IsOpen U → ∀ f ∈ U,
    ∃ V, IsClopen V ∧ f ∈ V ∧ V ⊆ U := by
  intro U op f hf
  obtain ⟨D,od,rfl⟩ := isOpen_induced_iff.mp op
  obtain ⟨⟨K,n⟩,⟨ck,_⟩,sub⟩ := (neighborhood_basis f.val).mem_iff.mp
    (od.mem_nhds (show f.val ∈ D from hf))
  let ε := (1/2 : ℝ)^n
  have he : 0 < ε := by unfold ε; positivity
  choose W wo wp V vc vf good using A.small_window f (K := K) ck he
  obtain ⟨s,hs⟩ := IsCompact.elim_finite_subcover (s := K) ck W wo
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,wp ⟨p,hp⟩⟩)
  refine ⟨⋂ p ∈ s, V p, isClopen_biInter_finset (fun i _ => vc i),
    mem_iInter₂.mpr (fun i _ => vf i), ?_⟩
  intro g hg
  apply sub
  intro q hq
  obtain ⟨p,hp,hpq⟩ := mem_iUnion₂.mp (hs hq)
  exact good p g (mem_iInter₂.mp hg p hp) q hq hpq

end Palette
end M0356