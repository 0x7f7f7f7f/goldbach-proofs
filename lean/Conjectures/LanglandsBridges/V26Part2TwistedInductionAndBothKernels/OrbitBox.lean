import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Transform

/-! The part of the standard orbit lying in the integral unipotent box
is relatively open. This allows an extension with controlled support. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

open scoped Pointwise

abbrev box := IT.orbit D.parG (D.stages 0) D.r

theorem box_subset : D.box ⊆ D.orb := IT.orbit_mono D.parG D.r (D.sub 0)

theorem box_iff (u) (hu : u ∈ D.un) :
    D.r*u ∈ D.box ↔ ∃ t ∈ D.stab, ∃ a ∈ D.stages 0, u=t*a := by
  constructor
  · rintro ⟨p,hp,a,ha,he⟩
    refine ⟨u*a⁻¹,(D.stab_iff _).mpr ⟨D.un.mul_mem hu (D.un.inv_mem (D.sub _ ha)),?_⟩,
      a,ha,(inv_mul_cancel_right u a).symm⟩
    rw [← mul_assoc,he,mul_inv_cancel_right,mul_inv_cancel_right]
    exact hp
  rintro ⟨t,ht,a,ha,rfl⟩
  exact ⟨D.r*t*D.r⁻¹,((D.stab_iff _).mp ht).2,a,ha,by simp [mul_assoc]⟩

theorem box_left {p x} (hp : p ∈ D.parG) : p*x ∈ D.box ↔ x ∈ D.box := by
  constructor
  · intro h
    simpa only [inv_mul_cancel_left,mul_one] using
      IT.orbit_stable _ _ _ _ h _ (D.parG.inv_mem hp) _ (D.stages 0).one_mem
  intro h
  simpa only [mul_one] using IT.orbit_stable _ _ _ _ h p hp _ (D.stages 0).one_mem

theorem stage_zero {a} (ha : a ∈ D.un) : a ∈ D.stages 0 ↔ K D.g a := by
  constructor
  · intro h i j
    simpa only [IT.cap,Nat.cast_zero,mul_zero,zpow_zero] using h.2 i j
  intro h
  exact IT.stage_of_norm D.g D.sc 0 a ha (by rw [pow_zero];exact h)

theorem box_conj {a u} (hh : a ∈ D.H) (ha : K D.g a) (hu : u ∈ D.stages 0) :
    a*u*a⁻¹ ∈ D.stages 0 :=
  (D.stage_zero (D.conj _ hh u (D.sub 0 hu)).1).mpr
    (kmul D.sc.ds.na (kmul D.sc.ds.na ha ((D.stage_zero (D.sub _ hu)).mp hu))
      (kinv D.sc.ds.na D.hg ha))

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace k] (emb : Topology.IsClosedEmbedding D.g)
include emb

omit [T2Space G] in
theorem box_open (m : ℕ) :
    IsCompact {a : G | a ∈ D.stages m ∧ D.r*a ∉ D.box} := by
  let V := {a : G | a ∈ D.un ∧ D.r*a ∈ D.box}
  let W := {a : G | ∃ b ∈ V, D.near (b⁻¹*a) 1}
  have ho : IsOpen W := by
    simp only [W,Set.ofPred_exists,Set.ofPred_and]
    apply isOpen_iUnion
    intro b
    by_cases hb : b ∈ V
    · simp only [hb,Set.ofPred_true,Set.univ_inter]
      exact (D.near_open emb 1).preimage (continuous_const.mul continuous_id)
    simp [hb]
  have he : {a : G | a ∈ D.stages m ∧ D.r*a ∉ D.box} = (D.stages m : Set G) ∩ Wᶜ := by
    ext a
    constructor
    · rintro ⟨ha,hn⟩
      refine ⟨ha,?_⟩
      rintro ⟨b,hb,hnear⟩
      have hbu := hb.1
      have hx : b⁻¹*a ∈ D.stages 0 :=
        (D.stage_zero (D.un.mul_mem (D.un.inv_mem hbu) (D.sub m ha))).mpr
          (IT.small_integral _ D.sc.ds.na _ hnear)
      apply hn
      simpa only [one_mul,mul_assoc,mul_inv_cancel_left] using
        IT.orbit_stable _ _ _ _ (show D.r*b ∈ D.box from hb.2) _ D.parG.one_mem _ hx
    rintro ⟨ha,hn⟩
    exact ⟨ha,fun h => hn ⟨a,⟨D.sub _ ha,h⟩,by rw [inv_mul_cancel];exact D.near_one zero_lt_one⟩⟩
  rw [he]
  exact (D.stage_compact emb m).inter_right ho.isClosed_compl

variable [LocallyCompactSpace G]

theorem box_separated {T} (ht : D.Boundary T) (x) (hx : x ∈ D.box) :
    x ∉ closure (D.orb \ D.box) := by
  have hn : x ∉ T := by
    obtain ⟨p,hp,u,hu,rfl⟩ := hx
    simpa only [mul_one] using D.disjoint ht p hp u (D.sub 0 hu) _ D.H.one_mem
  obtain ⟨K,hK,hKT,hkc⟩ := local_compact_nhds (ht.closed.isOpen_compl.mem_nhds hn)
  have hsub : K ∩ closure D.orb ⊆ D.orb :=
    fun _ h => Classical.byContradiction fun he => hKT h.1 (ht.frontier ⟨h.2,he⟩)
  obtain ⟨m,hm⟩ := IT.orbit_compact_stage D.parG D.un D.stages D.r
    (triClosed D.hg emb.continuous _) (D.stage_compact emb) D.mono D.union
    (cell_local D.hg emb.continuous _) _ (hkc.inter_right isClosed_closure) hsub
  let W := (D.parG : Set G) * ((fun a => D.r*a) '' {a | a ∈ D.stages m ∧ D.r*a ∉ D.box})
  have hw : IsClosed W := (triClosed D.hg emb.continuous _).mul_right_of_isCompact
    ((D.box_open emb m).image (continuous_const.mul continuous_id))
  have hxw : x ∉ W := by
    rintro ⟨p,hp,_,⟨a,⟨_,ha⟩,rfl⟩,rfl⟩
    exact ha ((D.box_left hp).mp hx)
  intro h
  obtain ⟨y,⟨hyk,hyw⟩,hy,hy'⟩ := mem_closure_iff.mp h _
    (isOpen_interior.inter hw.isOpen_compl) ⟨mem_interior_iff_mem_nhds.mpr hK,hxw⟩
  obtain ⟨p,hp,u,hu,he⟩ := hm ⟨interior_subset hyk,subset_closure hy⟩
  rw [mul_assoc] at he
  exact hyw ⟨p,hp,D.r*u,⟨u,⟨hu,fun h => hy' (he.symm ▸ (D.box_left hp).mpr h)⟩,rfl⟩,he.symm⟩

end Setup
end TJ
