import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.GroupComm
import Conjectures.LanglandsBridges.E8DeterminantLineAndIntegralHistories

/-! We use the root table of E8DeterminantLineAndIntegralHistories and
the lattice, sign and Chevalley identities of E8IntegralCartanObstruction. -/
noncomputable section
open scoped Classical
namespace Flag8
open EIC

abbrev J := Fin 8 ⊕ Fin 240
abbrev Dim := Fin 14
abbrev Mat (K : Type) := Matrix J J K
abbrev Block (K : Type) := Matrix Dim Dim K
abbrev Frame (K : Type) := Matrix J Dim K

def ν : L := ![10,5,7,4,8,6,4,2]
def μ : L := ![12,6,8,4,10,8,6,3]
def θ : L := ![6,3,4,2,5,4,3,2]
def η : L := ![6,3,4,2,5,4,3,1]
def δ (d : L) := ν -
  (if d 6 % 3 = 0 then 0 else if d 6 % 3 = 1 then ![2,1,2,2,1,0,0,0]
    else ![4,2,3,2,3,2,0,0])

def extNeg (u : L) := ht u < 0 ∧ (u 6 ≠ 0 ∨ u 7 ≠ 0)
def levi (u : L) := u 6 = 0 ∧ u 7 = 0

theorem θ_rt : Rt θ := by decide +kernel
theorem η_rt : Rt η := by decide +kernel
theorem β_rt : Rt beta := by decide +kernel
theorem θ_ip (u : L) : ip θ u = u 7 := by simp [ip,D,θ,Fin.sum_univ_succ]; ring
theorem η_ip (u : L) : ip η u = u 6 - u 7 := by simp [ip,D,η,Fin.sum_univ_succ]; ring
theorem ν_ip (u : L) : ip u ν = u 3 := by simp [ip,D,ν,Fin.sum_univ_succ]; ring
theorem μ_ip (u : L) : ip u μ = u 6 := by simp [ip,D,μ,Fin.sum_univ_succ]; ring
theorem EHist_B (u v : L) : EHist.B u v = D u v := by unfold EHist.B D; ring
theorem ht_sub (u v : L) : ht (u-v) = ht u - ht v := by
  rw [sub_eq_add_neg,ht_add,ht_neg,sub_eq_add_neg]

structure Lab where
  a : Fin 240 → L
  inj : Function.Injective a
  full : ∀ u : L, u ∈ Set.range a ↔ Rt u

namespace Lab
variable (l : Lab)

def root : J → L := Sum.elim (fun _ => 0) l.a
theorem rt (i : Fin 240) : Rt (l.a i) := (l.full _).mp ⟨i,rfl⟩
theorem cart (i : Fin 8) : l.root (.inl i) = 0 := rfl
theorem rad (i : Fin 240) : l.root (.inr i) = l.a i := rfl

def idx (u : L) : Fin 240 := if h : Rt u then ((l.full u).mpr h).choose else 0
def j (u : L) : J := .inr (l.idx u)
theorem idx_val {u : L} (hu : Rt u) : l.a (l.idx u) = u := by
  rw [idx,dite_eq_left hu]
  exact ((l.full u).mpr hu).choose_spec
theorem root_j {u : L} (hu : Rt u) : l.root (l.j u) = u := l.idx_val hu
theorem j_a (i : Fin 240) : l.j (l.a i) = .inr i :=
  congrArg Sum.inr (l.inj (l.idx_val (l.rt i)))
theorem eq_j_iff {u : L} (hu : Rt u) (i : J) : i = l.j u ↔ l.root i = u := by
  constructor
  · rintro rfl
    exact l.root_j hu
  · intro he
    cases i with
    | inl q => exact (rt_ne_zero hu he.symm).elim
    | inr q => exact congrArg Sum.inr (l.inj (he.trans (l.idx_val hu).symm))

theorem cases_root (i : J) : l.root i = 0 ∨ Rt (l.root i) := by
  cases i with
  | inl q => exact .inl rfl
  | inr q => exact .inr (l.rt q)

include l in
theorem table {u : L} (hu : Rt u) : ∃ i, EHist.roots i = u := by
  have hr (i : Fin 240) : Rt (EHist.roots i) := (EHist_B _ _).symm.trans (EHist.rel i)
  let f := fun i => l.idx (EHist.roots i)
  have hf (i) : l.a (f i) = EHist.roots i := l.idx_val (hr i)
  have hi : Function.Injective f := fun i j h => EHist.inj (by rw [← hf,← hf,h])
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hi (l.idx u)
  exact ⟨i,by rw [← hf,hi,l.idx_val hu]⟩

def plane (d : L) (w : Dim → J) :=
  Function.Injective w ∧ ∀ i, i ∈ Set.range w ↔ ip (l.root i) d = -2

end Lab

theorem neg_iff {u : L} (hu : Rt u) : extNeg u ↔ u 6 < 0 ∨ u 7 < 0 := by
  rcases lt_or_gt_of_ne (bruhatRoots.ht_ne u hu) with h | h
  · have := rt_neg_coord hu h 6
    have := rt_neg_coord hu h 7
    unfold extNeg
    omega
  · have := rt_pos hu h 6
    have := rt_pos hu h 7
    unfold extNeg
    omega

theorem neg_add {u v : L} (hu : Rt u) (hv : Rt v) (hn : extNeg u) (hm : extNeg v)
    (hs : Rt (u+v)) : extNeg (u+v) := by
  rw [neg_iff hs,Pi.add_apply,Pi.add_apply]
  have h₀ := rt_neg_coord hv hm.1 6
  have h₁ := rt_neg_coord hv hm.1 7
  have := (neg_iff hu).mp hn
  omega

end Flag8
