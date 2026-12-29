import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.OrbitBox

/-! Compatibility of the prescribed function on compact representatives. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

structure Reps [TopologicalSpace G] (C : Set G) : Prop where
  compact : IsCompact C
  sub : C ⊆ D.H
  onto : ∀ h ∈ D.H, ∃ b ∈ D.bor, ∃ d ∈ C, h=b*d
  small : ∀ c ∈ C, ∀ d ∈ C, c*d⁻¹ ∈ D.bor → D.near (c*d⁻¹) 1

def expand (v : ↥D.H → ℂ) (x : G) := by
  classical
  exact if h : x ∈ D.H then v ⟨x,h⟩ else 0

theorem expand_apply (v : ↥D.H → ℂ) (x : G) (hx : x ∈ D.H) :
    D.expand v x = v ⟨x,hx⟩ := by rw [expand,dite_eq_left hx]

theorem expand_bor {v : ↥D.H → ℂ} (hv : D.dst v) {a} (ha : a ∈ D.bor)
    {b} (hb : b ∈ D.H) :
    D.expand v (a*b) = D.out a * D.expand v b := by
  rw [D.expand_apply _ _ (D.H.mul_mem ha.1 hb),D.expand_apply _ _ hb]
  exact hv.1 ⟨a,ha.1⟩ (D.upper_of_bor ha) ⟨b,hb⟩

variable [TopologicalSpace G] {C : Set G}

theorem overlap (hc : D.Reps C) {a c u d p : G}
    (ha : a ∈ D.stages 0) (hC : c ∈ C) (hu : u ∈ D.un) (hD : d ∈ C)
    (hp : p ∈ D.parG) (he : D.r*a*c = p*(D.r*u*d)) :
    c*d⁻¹ ∈ D.bor ∧ D.chi p = 1 ∧ D.xi a = D.xi u ∧ D.r*u ∈ D.box := by
  let b := c*d⁻¹
  let t := a*(b*u*b⁻¹)⁻¹
  have hb : b ∈ D.H := D.H.mul_mem (hc.sub hC) (D.H.inv_mem (hc.sub hD))
  have hu' := D.conj _ hb _ hu
  have ht : t ∈ D.un := D.un.mul_mem (D.sub 0 ha) (D.un.inv_mem hu'.1)
  have htb : D.r*(t*b)*D.r⁻¹ = p := by
    apply mul_right_cancel (b:=D.r*u*d)
    rw [← he]
    dsimp only [t,b]
    group
  obtain ⟨hs,hb',hch⟩ := D.split_stab ht hb (htb.symm ▸ hp)
  have hnear := hc.small _ hC _ hD hb'
  have hki := kinv D.sc.ds.na D.hg (IT.small_integral D.g D.sc.ds.na b hnear)
  have hta : t*(b*u*b⁻¹) = a := inv_mul_cancel_right _ _
  have hζ := D.xi_mul _ ht _ hu'.1
  rw [hta,D.stab_trivial _ hs,hu'.2,one_mul] at hζ
  refine ⟨hb',htb ▸ hch.trans (D.transfer_small hnear hb'),hζ,?_⟩
  apply (D.box_iff u hu).mpr
  refine ⟨_,D.bor_normal (D.bor.inv_mem hb') (D.stab.inv_mem hs),
    _,D.box_conj (D.H.inv_mem hb) hki ha,?_⟩
  dsimp only [t]
  group

theorem compatible (hc : D.Reps C) {v : ↥D.H → ℂ} (hv : D.dst v)
    (a) (ha : a ∈ D.stages 0) (c) (hC : c ∈ C)
    (u) (hu : u ∈ D.stages 0) (d) (hD : d ∈ C)
    (p) (hp : p ∈ D.parG) (he : D.r*a*c = p*(D.r*u*d)) :
    D.xi a * D.expand v c = D.chi p * (D.xi u * D.expand v d) := by
  obtain ⟨hb,hp',hζ,_⟩ := D.overlap hc ha hC (D.sub 0 hu) hD hp he
  have h := D.expand_bor hv hb (hc.sub hD)
  rw [inv_mul_cancel_right,D.out_small (hc.small _ hC _ hD hb) hb,one_mul] at h
  rw [h,hp',one_mul,hζ]

variable [LocallyCompactSpace k] [IsTopologicalGroup G] (emb : Topology.IsClosedEmbedding D.g)
include emb

theorem reps_exist : ∃ C, D.Reps C := by
  obtain ⟨C,hc,hC,hcov⟩ := Flag.middle_group emb D.hn D.hg D.hs D.hZ D.tail_zero
  have hs (a) (ha : a ∈ D.H) : ∃ b ∈ D.bor, ∃ c ∈ C, a=b*c := by
    obtain ⟨b,hb,hu,h⟩ := hcov a ha
    exact ⟨b,(D.bor_iff _).mpr ⟨hb,hu⟩,h⟩
  obtain ⟨V,hv,hV,hvs,hsm⟩ := Ext.refine_reps D.H D.bor inf_le_left C hc hC hs
    (D.basis emb) _ (D.near_nhds emb zero_lt_one)
  exact ⟨V,hv,hV,hvs,hsm⟩

omit [LocallyCompactSpace k] in
theorem expand_local {v : ↥D.H → ℂ} (hv : D.dst v) :
    ∀ c ∈ D.H, ∀ᶠ d in 𝓝[(D.H : Set G)] c, D.expand v d = D.expand v c := by
  obtain ⟨ε,hε,h⟩ := hv.2
  apply Ext.local_right_on
  filter_upwards [D.near_nhds emb hε] with a ha hA x hx
  rw [D.expand_apply _ _ (D.H.mul_mem hx hA),D.expand_apply _ _ hx]
  exact h ⟨a,hA⟩ ha ⟨x,hx⟩

omit [LocallyCompactSpace k] [IsTopologicalGroup G] in
theorem xi_near : ∀ᶠ a in 𝓝 (1:G), D.xi a = 1 := by
  obtain ⟨δ,hδ,h⟩ := IT.zeta_open D.hn D.g D.ψ D.L (fun _ => 1) D.add D.zero D.eps
  exact (D.near_nhds emb hδ).mono h

end Setup
end TJ
