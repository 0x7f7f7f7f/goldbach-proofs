import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ScaleRaw
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.EigenSpin
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitOrthogonal

/-! Extending the prescribed flag by the given isotropic line. -/
noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

open IW

def endIx (hn : 2 ≤ n) : Fin n := ⟨n-1,by omega⟩
def early (i : Fin (n-1)) : Fin n := ⟨i.val,by omega⟩

theorem early_ne (hn : 2 ≤ n) (i : Fin (n-1)) : early i ≠ endIx hn :=
  fun h => i.isLt.ne (congrArg Fin.val h)

theorem fin_cases_last (hn : 2 ≤ n) (i : Fin n) :
    i = endIx hn ∨ ∃ j : Fin (n-1), i = early j := by
  by_cases h : i.val = n-1
  · exact Or.inl (Fin.ext h)
  exact Or.inr ⟨⟨i.val,by omega⟩,rfl⟩

structure Line (x : P k n) : Prop where
  picked : Input.picked D.hn x
  ker : D.L x = 0
  nonzero : x ≠ 0
  iso : Q x = 0

def hasLine := ∃ x, Input.picked D.hn x ∧ D.L x = 0 ∧ x ≠ 0 ∧ Q x = 0

variable {D} {x : P k n}

theorem Line.mem (hx : D.Line x) : x ∈ space D.L := by
  refine ⟨(mid_eq _).mpr ?_,hx.ker⟩
  intro i hi'
  exact hx.picked i (fun h => hi' (h ▸ lev_hi D.hn))
    (fun h => hi' (h ▸ lev_hi_f D.hn)) (fun h => hi' (by rw [h];rfl))

theorem Line.out (hx : D.Line x) (i) (hi' : i ∉ Set.range (Spin.idx D.hn)) :
    x i = 0 :=
  hx.picked i (fun h => hi' ((Spin.idx_range _ _).mpr (.inl h)))
    (fun h => hi' ((Spin.idx_range _ _).mpr (.inr (.inl h))))
    (fun h => hi' ((Spin.idx_range _ _).mpr (.inr (.inr h))))

theorem Line.restrict_ne (hx : D.Line x) : x ∘ Spin.idx D.hn ≠ 0 := by
  intro h
  apply hx.nonzero
  funext i
  by_cases he : i ∈ Set.range (Spin.idx D.hn)
  · obtain ⟨j,rfl⟩ := he
    exact congrFun h j
  exact hx.out _ he

theorem Line.tail_zero (hx : D.Line x) (i : Fin (n-1)) : x (e (Inert.tail i)) = 0 :=
  hx.picked _ (fun h => lead_ne D.hn i (Sum.inl.inj h)) (by simp [e,f]) (by simp [e,z])

theorem Line.off (hx : D.Line x) (i) (hi' : i ≠ hi D.hn) : x (f i) = 0 :=
  hx.picked _ (by simp [e,f]) (by simp [f,hi']) (by simp [f,z])

variable (D)
def restrictFirst : (Fin n → k) →ₗ[k] A k n :=
  LinearMap.pi fun i => LinearMap.proj (early i)

def initial (x : P k n) : (Fin n → k) →ₗ[k] P k n :=
  ((front D.hn).comp restrictFirst) + (LinearMap.proj (endIx D.hn)).smulRight x

theorem initial_apply (x : P k n) (u : Fin n → k) :
    D.initial x u = front D.hn (fun i => u (early i)) + u (endIx D.hn) • x := rfl

theorem initial_idx (x : P k n) (u : Fin n → k) :
    D.initial x u ∘ Spin.idx D.hn = u (endIx D.hn) • (x ∘ Spin.idx D.hn) := by
  have h := front_e_zero D.hn (fun i => u (early i)) (hi D.hn) (fun i => (lead_ne D.hn i).symm)
  funext i
  rw [initial_apply]
  fin_cases i <;> simp [Spin.idx,h,front_f,front_z]

variable {D}
theorem Line.initial_e (hx : D.Line x) (u : Fin n → k) (i : Fin (n-1)) :
    D.initial x u (e (Inert.tail i)) = u (early i) := by
  rw [initial_apply,Pi.add_apply,Pi.smul_apply,hx.tail_zero i,smul_zero,add_zero]
  exact front_e _ _ _

theorem Line.initial_mem (hx : D.Line x) (u : Fin n → k) :
    D.initial x u ∈ space D.L := by
  rw [initial_apply]
  apply (space D.L).add_mem _ ((space D.L).smul_mem _ hx.mem)
  rw [front,Fintype.linearCombination_apply]
  apply Submodule.sum_mem
  intro i _
  apply (space D.L).smul_mem
  exact ⟨mid_std (lev_tail i),(D.tail_zero i).1⟩

theorem Line.initial_iso (hx : D.Line x) (u : Fin n → k) : Q (D.initial x u) = 0 := by
  have hf (i) (hi' : i ≠ hi D.hn) : D.initial x u (f i) = 0 := by
    simp [initial_apply,front_f,hx.off i hi']
  have he := (Spin.Q_block D.hn x hx.off).trans hx.iso
  rw [← Spin.Q_block D.hn _ hf,D.initial_idx]
  simp only [Spin.Q,Pi.smul_apply,smul_eq_mul] at he ⊢
  linear_combination (u (endIx D.hn))^2 * he

theorem Line.initial_injective (hx : D.Line x) : Function.Injective (D.initial x) := by
  intro u v h
  funext i
  rcases fin_cases_last D.hn i with rfl|⟨j,rfl⟩
  · have he := congrArg (fun y : P k n => y ∘ Spin.idx D.hn) h
    rw [D.initial_idx,D.initial_idx] at he
    exact smul_left_injective k hx.restrict_ne he
  rw [← hx.initial_e u j,h, hx.initial_e]

end Setup
end TJ
