import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ScaleSubspace

/-! The normalized data use the given group and subgroup, and leave
the valuation, characters and inducing parameters unchanged. -/

noncomputable section
namespace TJ.Raw
open LiuInert LiuInert.Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ} (R : Raw k G n)

theorem scale : Scale k R.q R.ord R.π :=
  ⟨IFreq.balls R.q R.ord R.π R.hq R.na R.hp R.ho R.norm R.reps, R.hp, R.ho, R.norm⟩

theorem representative : ∃ a, MonoRep R.g₁ (wStd R.hn) a :=
  IW.represent R.g₁ R.g₁_model _ (signed_std R.hn)

def setup : Setup k G n where
  hn := R.hn
  q := R.q
  ord := R.ord
  π := R.π
  sc := R.scale
  reps := R.reps
  ψ := R.ψ
  add := R.add
  zero := R.zero
  nontriv := R.nontriv
  eps := R.eps
  g := R.g₁
  gi := R.g₁_inj
  hg := R.g₁_model
  L := R.L₁
  hL := R.L₁_mid
  tail_zero := R.L₁_tail
  hZ := R.L₁_nondeg
  H := R.H
  hs := R.g₁_spec
  α := R.α
  αne := R.αne
  z₀ := R.z
  zne := R.zne
  s := R.s
  sign := R.sign
  r := R.representative.choose
  hr := R.representative.choose_spec

lemma pg_eq : Input.pg R.hn = level n := by
  have h (i : J n) : (if i = hi R.hn then n else i.val/2) = blockN i := by
    have h' : i = hi R.hn ↔ i.val+1 = 2*n := by
      simp only [Fin.ext_iff, hi]
      omega
    simp only [blockN, h']
  funext i
  rcases i with i | i | ⟨⟩
  · exact h i
  · exact congrArg (fun x => 2*n-x) (h i)
  · rfl

lemma setup_par (a : G) : a ∈ R.setup.parG ↔ R.P a := by
  unfold P
  rw [R.pg_eq]
  change Par R.g₁ a ↔ _
  constructor
  · intro h i j hj
    exact (R.C_zero _ i j).mp (h hj)
  · intro h i j hj
    exact (R.C_zero _ i j).mpr (h i j hj)

lemma setup_un (a : G) : a ∈ R.setup.un ↔ R.N a := by
  change U R.g₁ a ↔ U R.g a
  unfold U
  rw [R.g₁_apply]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun _ => ?_
  by_cases h : i = j
  · subst j
    rw [R.C_same _ _ _ rfl]
  · rw [ite_eq_right h, R.C_zero]

lemma setup_upper (a : G) : Flag.upper R.setup.g a ↔ R.B a := by
  change Flag.upper R.g₁ a ↔ Flag.upper R.g a
  unfold Flag.upper
  simp only [R.g₁_apply, ne_eq, R.C_zero]

lemma setup_entry (a : G) (i j : J n) :
    R.setup.g a (e i) (e j) = R.g a (e i) (e j) := R.C_same _ _ _ rfl

end TJ.Raw
