import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Character
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Refine
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ExtendOrbit

/-! Stabilizer, orbital character and relative indices at the standard flag. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

abbrev bor : Subgroup G := D.H ⊓ triSub (τ n) D.hg

theorem upper_of_bor {a} (ha : a ∈ D.bor) : Flag.upper D.g a := by
  intro i j hj
  have h : τ n j ≤ i.val := by
    by_contra! h
    exact hj (ha.2 (by rw [tau_tail];exact h))
  have hlev : lev n j = n := by
    by_contra hn
    exact hj (D.hdiag a ha.1 _ _ (by rw [lev_tail];exact hn))
  rcases IW.tau_low D.hn (show τ n j < n by omega) with ⟨l,rfl⟩|⟨l,rfl⟩
  · rw [lev_pre_f] at hlev
    omega
  rw [tau_tail] at h
  exact ⟨l,h,rfl⟩

theorem bor_iff (a) : a ∈ D.bor ↔ a ∈ D.H ∧ Flag.upper D.g a :=
  ⟨fun h => ⟨h.1,D.upper_of_bor h⟩,fun h => ⟨h.1,D.tau a h.1 h.2⟩⟩

theorem par_iff (a) : D.r*a*D.r⁻¹ ∈ D.parG ↔ (D.g a).BlockTriangular (τ n) := by
  change (D.g (D.r*a*D.r⁻¹)).BlockTriangular (level n) ↔ _
  rw [D.hr.ftri,level_w D.hn]

theorem stab_iff (u) : u ∈ D.stab ↔ u ∈ D.un ∧ D.r*u*D.r⁻¹ ∈ D.parG := by
  rw [par_iff]
  rfl

theorem bor_normal {a} (ha : a ∈ D.bor) {u} (hu : u ∈ D.stab) :
    a*u*a⁻¹ ∈ D.stab :=
  ⟨(D.conj _ ha.1 _ hu.1).1,tri_mul (tri_mul ha.2 hu.2) (tri_inv D.hg ha.2)⟩

theorem pull_bor {a} (ha : a ∈ D.bor) : IT.pull a D.stab = D.stab := by
  ext u
  rw [IT.mem_pull]
  constructor
  · intro h
    simpa only [inv_inv,inv_mul_cancel_left,inv_mul_cancel_right,mul_assoc,
      inv_mul_cancel,mul_inv_cancel,mul_one] using D.bor_normal (D.bor.inv_mem ha) h
  exact D.bor_normal ha

theorem block_diag {u a} (hu : u ∈ D.un) (ha : a ∈ D.H)
    (i j) (he : lev n i = lev n j) : D.g (u*a) i j = D.g a i j := by
  rw [map_mul,Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [show D.g u i i = 1 from (hu _ _ le_rfl).trans (ite_eq_left rfl),one_mul]
  · intro l _ hl
    by_cases h : lev n l = lev n j
    · rw [hu i l (h.trans he.symm).le,ite_eq_right hl.symm,zero_mul]
    rw [D.hdiag _ ha l j h,mul_zero]
  simp

theorem split_stab {u a} (hu : u ∈ D.un) (ha : a ∈ D.H)
    (h : D.r*(u*a)*D.r⁻¹ ∈ D.parG) :
    u ∈ D.stab ∧ a ∈ D.bor ∧ D.chi (D.r*(u*a)*D.r⁻¹) = D.chi (D.r*a*D.r⁻¹) := by
  have ht := (D.par_iff _).mp h
  have hb : (D.g a).BlockTriangular (τ n) := by
    intro i j hij
    by_cases he : lev n i = lev n j
    · exact (D.block_diag hu ha _ _ he).symm.trans (ht hij)
    exact D.hdiag a ha i j he
  have hs : u ∈ D.stab := by
    refine ⟨hu,?_⟩
    change (D.g u).BlockTriangular (τ n)
    simpa only [mul_inv_cancel_right] using tri_mul ht (tri_inv D.hg hb)
  have hp := ((D.stab_iff _).mp hs).2
  refine ⟨hs,⟨ha,hb⟩,?_⟩
  rw [show D.r*(u*a)*D.r⁻¹ = (D.r*u*D.r⁻¹)*(D.r*a*D.r⁻¹) by simp only
    [mul_assoc,inv_mul_cancel_left],D.chi_mul _ hp _ ((D.par_iff _).mpr hb),
    D.mono_chi D.hr hu hp,one_mul]

theorem frame_ok (i) : D.L (IW.frame D.g 1 i) = 0 := by
  rw [IW.frame,inv_one,map_one,Matrix.one_mulVec]
  exact (D.tail_zero i).1

theorem stab_trivial (u) (hu : u ∈ D.stab) : D.xi u = 1 := by
  simpa only [inv_one,one_mul,mul_one] using
    IFreq.stab_char D.hn D.hg (IW.Diag.one D.g) D.ψ D.zero D.L (fun _ => 1) D.frame_ok hu

theorem stab_shift (v : ↥D.S) (u) (hu : u ∈ D.stab) (x : G) :
    v.val (D.r*u*x) = v.val (D.r*x) :=
  D.mono_invariant D.hr v hu.1 (by rw [level_w];exact hu.2) x

theorem stab_cov (v : ↥D.S) (u) (hu : u ∈ D.stab) :
    v.val (D.r*u) = D.xi u * v.val D.r := by
  rw [D.stab_trivial _ hu,one_mul]
  simpa only [mul_one] using D.stab_shift v u hu 1

theorem bor_cov {a} (ha : a ∈ D.bor) (v : ↥D.S) :
    v.val (D.r*a) = D.chi (D.r*a*D.r⁻¹) * v.val D.r := by
  simpa only [inv_mul_cancel_right,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_one]
    using D.cov v _ ((D.par_iff a).mpr ha.2) D.r

theorem modulus [LocallyCompactSpace k] (a) (ha : a ∈ D.bor) :
    IT.Modulus (fun m => D.stages m ⊓ D.stab) a (D.delta a) := by
  have hm := IW.middle_of_H D.hg D.hs ha.1
  have hn : ∀ j : Fin (n-1), ∀ l : I n,
      (∀ t : Fin (n-1), t ≤ j → l ≠ e (Inert.tail t)) →
      D.g a l (e (Inert.tail j))=0 := by
    intro j l h
    by_contra hne
    obtain ⟨t,ht,he⟩ := D.upper_of_bor ha j l hne
    exact h t ht he
  have h := IFreq.standard_modulus D.sc D.reps D.hn D.g D.gi D.hg 1
    (IW.Diag.pull_S D.hg (IW.Diag.one D.g)) a (by simpa using D.pull_bor ha)
    (by simpa using hm.pre) (by simpa using hn)
    (by simpa using (D.hdiag _ ha.1).tail_ne D.hn D.hg ha.2)
  simp only [one_mul,inv_one,mul_one,IT.pull_one] at h
  unfold delta diag
  rw [← IFreq.cell_prod]
  exact h

end Setup
end TJ
