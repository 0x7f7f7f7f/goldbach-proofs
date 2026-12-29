import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Action

/-! Adapt the orbit test from the verified
`OrthogonalInertDescentBothWittCases.Selection` to the entire induction.
The spin character is trivial on the conjugated unipotent elements, so the
same signed-position tests apply, without a spherical generator. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

theorem live_left {a b} (ha : Par D.g a)
    (hl : Live D.g D.sc D.xi D.S (a*b)) : Live D.g D.sc D.xi D.S b := by
  intro m
  obtain ⟨x,hx,h⟩ := hl m
  exact ⟨x,fun hz => hx (D.zeros x a ha b hz),h⟩

theorem live_test {a r} {w : Equiv.Perm (I n)} (hr : MonoRep D.g w r)
    (ha : IW.Diag D.g a) (hl : Live D.g D.sc D.xi D.S (r*a)) :
    Pass D.g D.xi (level n ∘ w) a := by
  intro u hu hp
  have ht := normalize_U D.hg (ha.inv D.hg).tri hu
  rw [inv_inv] at ht
  obtain ⟨j,hj⟩ := D.union _ ht
  obtain ⟨x,hx,he⟩ := hl j
  apply mul_right_cancel₀ hx
  rw [one_mul,← he _ hj,← mul_assoc,← mul_assoc,mul_inv_cancel_right,D.mono_invariant hr x hu hp]

theorem selected {b} (hl : Live D.g D.sc D.xi D.S b) :
    ∃ p ∈ D.parG, ∃ h ∈ D.H, ∃ u ∈ D.un, b = p*D.r*h*u := by
  obtain ⟨w,v,l,c,hw,hv,hb,hc,rfl⟩ := bruhat D.hg b
  obtain ⟨a,u,ha,hu,rfl⟩ := IW.factor_lev D.hg (b_lev hc)
  have h : Live D.g D.sc D.xi D.S (v*a) := by
    rw [← mul_assoc,mul_assoc l] at hl
    exact D.live_left (bpar hb) (hl.right hu)
  have hh := pass_first D.hn D.hg ha D.nontriv (fun _ => one_ne_zero) D.hL D.hZ
    ((level_axis n).comp hw) (D.live_test hv ha h)
  obtain ⟨p,d,hp,hd,rfl⟩ := IW.align D.hn D.hg hw hv D.hr hh
  have hd' := hd.mul ha
  simp only [mul_assoc] at h
  have hat := D.live_test D.hr hd' (D.live_left hp h)
  rw [level_w D.hn] at hat
  have hf (i) : D.L (IW.frame D.g (d*a) i) = 0 := by
    apply pass_middle D.hn D.hg hd' D.nontriv (tau_axis n) hat _ (lev_tail i)
    rw [tau_tail,F,tau_pre_f]
    dsimp [lastP]
    omega
  obtain ⟨t,ht,b,hb',he⟩ := IW.frame_orbit D.hn D.hg D.H D.hZ D.hs hd'
    (IW.Diag.one D.g) hf D.frame_ok D.hr
  refine ⟨l*p*t,D.parG.mul_mem (tri_mul (bpar hb) hp) ht,b,hb',u,hu,?_⟩
  calc
    _ = l*p*(D.r*(d*a))*u := by simp only [mul_assoc]
    _ = _ := by rw [he,mul_one];simp only [mul_assoc]

variable [LocallyCompactSpace k] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (emb : Topology.IsClosedEmbedding D.g)
include emb

theorem detect (v : ↥D.S) {T : Set G} (hT : IsClosed T)
    (hst : IT.Stable D.parG D.un T)
    (hne : ∀ m, ∃ y ∈ T, (D.avg m v).val y ≠ 0) :
    ∃ p ∈ D.parG, ∃ h ∈ D.H, ∃ u ∈ D.un, p*D.r*h*u ∈ T ∧
      ∃ N : ℕ, ∀ m ≥ N, (D.avg m v).val (p*D.r*h*u) ≠ 0 := by
  obtain ⟨C,hc,hC⟩ := Flag.ambient emb D.hg
  obtain ⟨x,hx,N,hn⟩ := IT.detect_average D.parG D.un C T D.stages v D.avg D.isAvg
    (triClosed D.hg emb.continuous _) hc hC
    (fun i => emb.isEmbedding.isInducing.isCompact_iff.mpr (IT.stage_compact D.g D.sc D.hg i))
    D.mono D.sub D.union (cell_local D.hg emb.continuous)
    (fun y => closed_support emb.continuous (D.sm y)) D.zeros hT hst hne
  have hl := live_of_average D.avg D.isAvg v (N:=N) (b:=x) (fun m hm => (hn m hm).1)
  obtain ⟨p,hp,h,hh,u,hu,rfl⟩ := D.selected hl
  exact ⟨p,hp,h,hh,u,hu,hx,N,fun m hm => (hn m hm).1⟩

theorem kernel_test (x : ↥D.S)
    (hz : ∀ h ∈ D.H, ∃ i, ∀ u ∈ D.un, (D.avg i (D.act h x)).val (D.r*u) = 0) :
    x ∈ D.R := by
  refine IT.kernel_from_orbits D.act LinearMap.id D.acts D.zeros D.isAvg D.sub D.mono D.conj
    D.stage_conj D.r x ?_ ?_
  · intro hx
    have h (m) : ∃ y ∈ (Set.univ : Set G), (D.avg m x).val y ≠ 0 := by
      by_contra! hn
      have he : D.avg m x = 0 := Subtype.ext (funext fun y => hn y (Set.mem_univ _))
      have hm := D.avg_mod m x
      rw [he,zero_sub] at hm
      exact hx (D.R.neg_mem_iff.mp hm)
    obtain ⟨p,hp,b,hb,u,hu,_,ht⟩ := D.detect emb x isClosed_univ
      (fun _ _ _ _ _ _ => Set.mem_univ _) h
    exact ⟨p,hp,b,hb,u,hu,ht⟩
  intro h hh y hy
  have he : y = D.act h x := Subtype.ext (funext hy)
  rw [he]
  exact hz h hh

end Setup
end TJ
