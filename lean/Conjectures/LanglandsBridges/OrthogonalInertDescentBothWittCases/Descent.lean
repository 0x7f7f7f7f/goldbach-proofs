import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Vanishing
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Witt
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Frames
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Integration
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Modulus
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Transfer

/- 消去边界，计算轨道积分的权重，构造非分裂情形的函数模型。 -/

namespace LiuInert

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b d r : G} {hn : 2 ≤ n} {ψ : k → ℂ} {L : P k n →ₗ[k] k}
    {c : A k n} {ord : k → ℤ} {π : k} {α : J n → ℂ}
    {X : Submodule ℂ (G → ℂ)} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}
    {s : Scale k q ord π} {H : Subgroup G} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : G →* Module.End ℂ V} {J₀ : ↥X →ₗ[ℂ] V}

variable [LocallyCompactSpace k] (D : Scene s g hn α ψ L c r X R)
include D

theorem Scene.cut (hJ : Presents ρ J₀) (hs : Hspec g L H) (hd : Admissible g L d) :
    ∃ T : Set G, (∀ a ∈ T, ∀ h ∈ H, a*h ∈ T) ∧
      (∀ v : V, ∃ x : ↥X, (∀ a ∈ T, x.val a = 0) ∧
        v-J₀ x ∈ IT.relations ρ (IT.unip g) (ζ hn g ψ L c)) ∧
      ∀ x : ↥X, (∀ a ∈ T, x.val a = 0) →
        IT.BoundedAt (r*d) (IT.unip g) (IT.pull d (Szero D.hg)) (IT.stage g s) x := by
  let _ : TopologicalSpace G := TopologicalSpace.induced g inferInstance
  obtain ⟨ht,h2,hlc,hsc,emb⟩ := model_topology D.gi D.hg
  obtain ⟨T,hT,hst,hr,hdiff⟩ := cell_boundary D.hg emb.continuous (level_axis n)
    (signed_std hn) D.hr
  refine ⟨T,?_,?_,?_⟩
  · intro a ha h hh
    have hm := IW.middle_diag D.hg (IW.middle_of_H D.hg hs hh)
    simpa only [one_mul] using hst a ha _ (parSub D.hg).one_mem h hm.tri
  · intro v
    obtain ⟨x,rfl⟩ := hJ.onto v
    have ht : IT.Stable (parSub D.hg) (IT.unip g) T :=
      fun y hy p hp u hu => hst y hy p hp u (u_lev hu)
    have hz : ∃ m, ∀ a ∈ T, (R m x).val a = 0 := by
      by_contra! he
      obtain ⟨l,hp,b,hb,u,hu,hy,_⟩ := D.detect emb x hT ht he
      have hv := hst _ hy _ ((parSub D.hg).inv_mem hp) _
        ((triSub (lev n) D.hg).inv_mem ((triSub (lev n) D.hg).mul_mem hb.1.tri (u_lev hu)))
      apply hr
      simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left,
        mul_inv_cancel,mul_one] using hv
    obtain ⟨m,hm⟩ := hz
    exact ⟨R m x,hm,by
      simpa only [neg_sub] using (IT.relations ρ (IT.unip g) (ζ hn g ψ L c)).neg_mem
        ((D.avg m).modulo ρ J₀ hJ.act (IT.stage_le g s m) x)⟩
  intro x hx
  exact D.bounded emb hd.1 x (b:=r*d)
    ⟨1,(parSub D.hg).one_mem,1,(IT.unip g).one_mem,by rw [one_mul,mul_one]⟩
    (fun y hy => hx y (hdiff d hd.1.tri hy))

theorem Scene.class_kernel (hJ : Presents ρ J₀) (hs : Hspec g L H)
    (hd : Admissible g L d) (x : ↥X)
    (hz : ∀ h ∈ H, ∀ y : ↥X, (∀ a, y.val a = x.val (a*h)) →
      ∃ i, ∀ u ∈ IT.unip g, (R i y).val (r*d*u) = 0) :
    J₀ x ∈ IT.relations ρ (IT.unip g) (ζ hn g ψ L c) := by
  have hc := IW.conjugate hn g ψ L c H D.hZ hs
  refine IT.kernel_from_orbits (P:=parSub D.hg) ρ J₀ hJ.act D.cov.zeros D.avg
    (IT.stage_le g s) (IT.stage_mono g s) hc
    (fun h hh => IT.stage_conj g s D.hg h (fun a ha => (hc h hh a ha).1))
    (r*d) x ?_ hz
  intro hx
  obtain ⟨l,hl,a,ha,u,hu,N,hN,_⟩ := D.detect_class hJ x hx
  obtain ⟨p,hp,b,hb,he⟩ := IW.frame_orbit hn D.hg H D.hZ hs ha.1 hd.1 ha.2 hd.2 D.hr
  exact ⟨l*p,(parSub D.hg).mul_mem hl hp,b,hb,u,hu,N,by
    simpa only [he,mul_assoc] using hN⟩

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b d r : G} {hn : 2 ≤ n} {ψ : k → ℂ} {L : P k n →ₗ[k] k}
    {c : A k n} {ord : k → ℤ} {π : k} {α : J n → ℂ}
    {X : Submodule ℂ (G → ℂ)} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}
    {s : Scale k q ord π} {H : Subgroup G} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : G →* Module.End ℂ V} {J₀ : ↥X →ₗ[ℂ] V}
    {W : IW.WittMap k n} {pr : P k n →ₗ[k] A k n}

def borelH (g : G →* M k n) (H : Subgroup G) (W : IW.WittMap k n) (b : G) :=
  b ∈ H ∧ ∀ i : Fin (n-1), ∃ u : A k n,
    (g b).mulVec (W (Pi.single i 1,0,0)) = W (u,0,0) ∧ ∀ j, i < j → u j = 0

def weightH (g : G →* M k n) (q : ℕ) (ord : k → ℤ) (α : J n → ℂ)
    (W : IW.WittMap k n) (pr : P k n →ₗ[k] A k n) (b : G) :=
  ∏ i : Fin (n-1), (α (lft i) / (q:ℂ)^(n-1-i.val)) ^
    ord (pr ((g b).mulVec (W (Pi.single i 1,0,0))) i)

theorem pull_normal {S : Subgroup G} (he : IT.pull (d*b*d⁻¹) S = S) :
    IT.pull b (IT.pull d S) = IT.pull d S := by
  have h := congrArg (IT.pull d) he
  rw [← IT.pull_mul,mul_assoc,inv_mul_cancel,mul_one,IT.pull_mul] at h
  exact h

variable [LocallyCompactSpace k] (D : Scene s g hn α ψ L c r X R)
include D

theorem Scene.weight (hs : Hspec g L H) (hQ : ∀ x y u, Q (W (x,y,u)) = (∑ i, x i * y i) + Q (W (0,0,u)) ∧
      pr (W (x,y,u)) = x)
    (hd : IW.MiddleIso (g d)) (hf : ∀ i, IW.frame g d i = W (Pi.single i 1,0,0))
    (hb : borelH g H W b) :
    IT.pull b (IT.pull d (Szero D.hg)) = IT.pull d (Szero D.hg) ∧
    ∃ χ ν : ℂ, IT.Modulus (fun i => IT.stage g s i ⊓ IT.pull d (Szero D.hg)) b ν ∧
      (∀ z : ↥X, z.val (r*d*b) = χ * z.val (r*d)) ∧ χ*(1/ν) = weightH g q ord α W pr b := by
  have hbb := IW.middle_of_H D.hg hs hb.1
  have hnorm := IW.frame_normal hn D.hg hQ hd hf hbb hb.2
  obtain ⟨htail,he⟩ := IW.tri_frame hQ hf hb.2
  have hc := IW.MiddleIso.conj D.hg hd hbb
  have hdg := IW.middle_diag D.hg hc
  have ht := IW.tau_tri hn D.hg hdg htail
  have hm := IFreq.standard_modulus s D.reps hn g D.gi D.hg d
    (IW.Diag.pull_S D.hg (IW.middle_diag D.hg hd)) b hnorm hc.pre htail
    (IW.Diag.tail_ne hn D.hg hdg ht)
  let t := d*b*d⁻¹
  refine ⟨pull_normal hnorm,pwt g ord q hn α (r*t*r⁻¹),_,hm,?_,?_⟩
  · intro x
    have eq : r*d*b = r*t*r⁻¹*(r*d) := by
      simp only [t,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
    exact (congrArg x.val eq).trans (D.cov x _ (IW.par_member D.hg hn D.hr ht) _)
  dsimp only [t]
  rw [IW.par_weight s D.hg hn D.p D.hr hc ht,
    IFreq.cell_prod q (n:=n) (fun j => ord (g (d*b*d⁻¹) (e (tail j)) (e (tail j))))]
  simpa only [weightH,he] using IW.scalar_weight s α
    (fun j => g (d*b*d⁻¹) (e (tail j)) (e (tail j)))

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b d r : G} {hn : 2 ≤ n} {ψ : k → ℂ} {L : P k n →ₗ[k] k}
    {c : A k n} {ord : k → ℤ} {π : k} {α : J n → ℂ}
    {X : Submodule ℂ (G → ℂ)} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}
    {s : Scale k q ord π} {H : Subgroup G} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : G →* Module.End ℂ V} {J₀ : ↥X →ₗ[ℂ] V}
    {W : IW.WittMap k n} {pr : P k n →ₗ[k] A k n}

variable [LocallyCompactSpace k] (D : Scene s g hn α ψ L c r X R)
include D

theorem Scene.descent (hJ : Presents ρ J₀) (hs : Hspec g L H)
    (hW : Function.Injective W) (hw : Set.range W = Z L)
    (hQ : ∀ x y u, Q (W (x,y,u)) = (∑ i, x i * y i) + Q (W (0,0,u)) ∧
      pr (W (x,y,u)) = x)
    {C : Type} [Group C] (p : C →* G) (χ : C → ℂ) :
    IT.Model g ρ H (IT.relations ρ (IT.unip g) (ζ hn g ψ L c)) p χ
      (borelH g H W) (weightH g q ord α W pr) := by
  obtain ⟨d,hd,hf⟩ := IW.select_frame D.hg W hW hw hQ
  have had : Admissible g L d := by
    refine ⟨IW.middle_diag D.hg hd,fun i => ?_⟩
    have hmem : IW.frame g d i ∈ Z L := by rw [← hw];exact ⟨_,(hf i).symm⟩
    exact hmem.2
  obtain ⟨T,hT,hsur,hbdd⟩ := D.cut hJ hs had
  obtain ⟨Λ,hzero,htrans⟩ := IT.integral (D.data had)
  refine IT.model_from_integral g ρ H _ p χ _ _ T J₀ Λ hJ.act D.smooth hT hsur ?_ ?_
  · intro x hx hz
    apply D.class_kernel hJ hs had x
    intro h hh y hy
    have hb := hbdd y (fun a ha => (hy a).trans (hx _ (hT a ha h hh)))
    exact (hzero y hb).mp (hz h hh y hy)
  intro x hx h hh hbor y hy
  have hb := hbdd y (fun a ha => (hy a).trans (hx _ (hT a ha h hh)))
  obtain ⟨hnorm,t,v,hv,ht,hw⟩ := D.weight hs hQ hd hf hbor
  have hm := IW.middle_of_H D.hg hs hh
  have he : IW.External g h := fun i hi => Or.inl (hm.2 i hi)
  have hc := IW.conjugate hn g ψ L c H D.hZ hs h hh
  have hΛ := htrans h t 1 v hnorm (fun a ha => (hc a ha).2)
    (he.stage_pull D.hg s) (he.inv.stage_pull D.hg s)
    (IW.modulus_U s g D.gi D.hg h hm) hv ht x y (hbdd x hx) hb hy
  rwa [hw] at hΛ

end Inert
end

end LiuInert
