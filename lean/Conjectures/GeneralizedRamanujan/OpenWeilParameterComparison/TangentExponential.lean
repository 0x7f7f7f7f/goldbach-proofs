import Conjectures.GeneralizedRamanujan.ClosedGroupWeilLift.RootContainment
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

local instance : Module ℚ (Module.End ℂ V) :=
  Module.compHom (Module.End ℂ V) (algebraMap ℚ ℂ)
local instance : IsScalarTower ℚ ℂ (Module.End ℂ V) :=
  ⟨fun a b x => by rw [Algebra.smul_def a b,mul_smul]; rfl⟩

theorem expTruncated (D : Module.End ℂ V) (n : ℕ) (hn : D ^ n = 0) (t : ℂ) :
    IsNilpotent.exp (t • D) = truncated n D t := by
  rw [IsNilpotent.exp_eq_sum (show (t • D) ^ n = 0 by rw [smul_pow, hn, smul_zero])]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_pow, ← IsScalarTower.algebraMap_smul ℂ ((i.factorial : ℚ)⁻¹), smul_smul]
  simp [div_eq_mul_inv, mul_comm]

theorem expInGroup (G : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed G)
    (D : Module.End ℂ V) (hd : Tangent G D) (hn : IsNilpotent D) (t : ℂ) :
    ∃ u ∈ G, u.val = IsNilpotent.exp (t • D) := by
  obtain ⟨k,hk⟩ := hn
  let n := k + 2
  have hn : D ^ n = 0 := by rw [show n = k + 2 from rfl, pow_add, hk, zero_mul]
  have nil (s : ℂ) : IsNilpotent (s • D) := ⟨n,by rw [smul_pow, hn, smul_zero]⟩
  obtain ⟨u,hu⟩ := IsNilpotent.isUnit_exp (nil t)
  refine ⟨u,?_,hu⟩
  let U := {x : Module.End ℂ V | ∃ u ∈ G, u.val = x}
  have ho : 1 ∈ U := ⟨1,G.one_mem,rfl⟩
  have hm : ∀ a ∈ U, ∀ b ∈ U, a*b ∈ U := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    exact ⟨u*v,G.mul_mem hu hv,rfl⟩
  have hpoly := Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates
    (Module.End ℂ V) D n (by unfold n; omega)
  apply hc
  intro p hp
  rw [hu,expTruncated D n hn]
  refine Conjectures.GeneralizedRamanujan.TangentRootContainment (Module.End ℂ V) D
    (truncated n D) (by rw [← expTruncated D n hn,zero_smul,IsNilpotent.exp_zero])
    (fun l => (hpoly l).2) ?_ (fun l => (hpoly l).1)
    U ho hm (fun q hq => hd q (fun u hu => hq _ ⟨u,hu,rfl⟩)) p ?_ t
  · intro a b
    simp only [← expTruncated D n hn,add_smul]
    exact IsNilpotent.exp_add_of_commute (((Commute.refl D).smul_left a).smul_right b)
      (nil a) (nil b)
  · rintro _ ⟨v,hv,rfl⟩
    exact hp v hv

theorem tangentUnit (G : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed G)
    (D : Module.End ℂ V) (hd : Tangent G D) (n : ℕ) (hn : D ^ n = 0) (t : ℂ) :
    ∃ u ∈ G, u.val = truncated n D t ∧ (u⁻¹).val = truncated n D (-t) := by
  obtain ⟨u,hu,he⟩ := expInGroup G hc D hd ⟨n,hn⟩ t
  refine ⟨u,hu,he.trans (expTruncated D n hn t),?_⟩
  apply u.mul_right_inj.mp
  rw [Units.mul_inv,he,← expTruncated D n hn,neg_smul]
  exact (IsNilpotent.exp_mul_exp_neg_self
    (show IsNilpotent (t • D) from ⟨n, by rw [smul_pow, hn, smul_zero]⟩)).symm

end
end ResearchSupport.Defs.Ramanujan.Integration
