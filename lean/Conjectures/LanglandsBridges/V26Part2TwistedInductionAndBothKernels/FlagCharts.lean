import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.FlagData
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Averages

/-! On the unit isotropic vectors perpendicular to the preceding hyperbolic
pairs we use open charts given by two reflections. -/

noncomputable section
namespace TJ.Flag
open LiuInert LiuInert.Inert LiuInert.IW
open Topology
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n m : ℕ}
  {g : G →* M k n} {H : Subgroup G}
namespace Data
variable (D : Data g H m)

def shell (i : Fin m) : Set (P k n) :=
  {x | x ∈ D.T ∧ Q x = 0 ∧ Perp x (D.old i) ∧ (∀ j < i, x (e (D.tag j)) = 0) ∧ ‖x‖ = 1}

theorem shell_compact [LocallyCompactSpace k] (i : Fin m) : IsCompact (D.shell i) := by
  let _ : ProperSpace k := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace k
  have h : IsClosed {x : P k n | x ∈ D.T ∧ Q x = 0 ∧ Perp x (D.old i) ∧
      (∀ j < i, x (e (D.tag j)) = 0)} := by
    simp only [old_iff,Set.ofPred_and, Set.ofPred_forall]
    refine D.T.isClosed_of_finiteDimensional.inter
      ((isClosed_eq IT.continuous_Q continuous_const).inter (IsClosed.inter ?_ ?_))
    · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply _) continuous_const
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) continuous_const
  have he : D.shell i = Metric.sphere (0 : P k n) 1 ∩
      {x : P k n | x ∈ D.T ∧ Q x = 0 ∧ Perp x (D.old i) ∧
      (∀ j < i, x (e (D.tag j)) = 0)} := by
    ext x
    simp only [shell,Set.mem_ofPred_eq,Set.mem_inter_iff,Metric.mem_sphere,dist_zero_right]
    tauto
  rw [he]
  exact (isCompact_sphere _ _).inter_right h

theorem shell_dual (i : Fin m) (x : P k n) (hx : x ∈ D.shell i) :
    ∃ a ∈ D.T, pol a x ≠ 0 ∧ Perp a (D.old i) := by
  obtain ⟨hT,hq,_,he,hn⟩ := hx
  have hex : ∃ a ∈ D.T, pol x a ≠ 0 := by
    by_contra! h
    simp [D.clean x hT hq h] at hn
  obtain ⟨a,ha,hax⟩ := hex
  refine ⟨a - part (D.cols i.val) a,D.T.sub_mem ha (D.fc_mem i a),?_,?_⟩
  · rwa [pol_sub,D.fcpol i a x he,sub_zero,pol_swap]
  rw [old_iff]
  intro j hj
  rw [Pi.sub_apply,part,Set.indicator_of_mem ((D.f_cols _ _).mpr hj),sub_self]

theorem chart (i : Fin m) (x : P k n) (hx : x ∈ D.shell i) :
    ∃ y ∈ D.T, ∃ b ∈ D.T, Q y = 0 ∧ Q b ≠ 0 ∧
      Perp y (D.old i) ∧ Perp b (D.old i) ∧ pol x y ≠ 0 ∧ (reflM b).mulVec y = D.E i := by
  by_cases he : pol x (D.E i) = 0
  · have hf : pol (D.F i) (D.E i) = 1 :=
      (fpol (D.E i) _).trans (by simp [E,std_ap])
    obtain ⟨a,ha,hax,hae,hap⟩ := joint_dual (D.shell_dual i x hx)
      (y:=D.E i) ⟨D.F i,D.right i,hf ▸ one_ne_zero,D.F_old i⟩
    let t := Q a / pol a (D.E i)
    let y := a - t • D.E i
    have hy : Q y = 0 := by
      dsimp only [y]
      rw [Q_sub,Q_smul,D.eq_zero,pol_swap a,pol_smul,pol_swap (D.E i)]
      simp [t,div_mul_cancel₀ _ hae]
    have hp : pol y (D.E i) ≠ 0 := by
      simpa [y,pol_sub,pol_smul,pol_self,D.eq_zero] using hae
    obtain ⟨hb,hs⟩ := refl_send hy (D.eq_zero i) hp
    have hym : y ∈ D.T := D.T.sub_mem ha (D.T.smul_mem _ (D.left i))
    have hyp : Perp y (D.old i) := hap.sub ((D.E_old i).smul t)
    refine ⟨y,hym,y-D.E i,D.T.sub_mem hym (D.left i),hy,hb,hyp,hyp.sub (D.E_old i),?_,hs⟩
    rw [pol_swap]
    simpa [y,pol_sub,pol_smul,(pol_swap (D.E i) x).trans he] using hax
  obtain ⟨b,hb,hbq,hp⟩ := clean_aniso D.clean D.dim D.E
  exact ⟨D.E i,D.left i,b,hb,D.eq_zero i,hbq,D.E_old i,
    by rintro _ ⟨j,_,rfl⟩; exact hp j,he,refl_fix ((pol_swap _ _).trans (hp i))⟩

theorem cont_pol (y : P k n) : Continuous fun x => pol x y :=
  ((IT.continuous_Q.comp (continuous_id.add continuous_const)).sub IT.continuous_Q).sub
    continuous_const

theorem cont_refl {x : P k n} (hx : Q x ≠ 0) : ContinuousAt (reflM : P k n → M k n) x := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have he : (fun u : P k n => reflM u i j) = fun u =>
      std (k:=k) j i - pol u (std j) / Q u * u i := by
    funext u
    rw [← mul_std (reflM u) i j,refl_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pol_swap]
  rw [he]
  exact continuousAt_const.sub (((cont_pol _).continuousAt.div IT.continuous_Q.continuousAt hx).mul
    (continuous_apply i).continuousAt)

end Data
end TJ.Flag
