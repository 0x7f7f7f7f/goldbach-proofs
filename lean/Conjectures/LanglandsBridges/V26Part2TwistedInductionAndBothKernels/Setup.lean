import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.FlagCompact
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SpinDet
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.Avg
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Selection
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Integration

/-! Coordinates for a single twisted induction, after scaling the left
half of each hyperbolic pair to put the last coefficient equal to one. -/

noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open Topology Filter

structure Setup (k G : Type) [NontriviallyNormedField k] [Group G] (n : ℕ) where
  hn : 2 ≤ n
  q : ℕ
  ord : k → ℤ
  π : k
  sc : Scale k q ord π
  reps : IFreq.Reps k q
  ψ : k → ℂ
  add : ∀ x y, ψ (x+y) = ψ x * ψ y
  zero : ψ 0 = 1
  nontriv : ∃ x, ψ x ≠ 1
  eps : ∃ ε : ℝ, 0 < ε ∧ ∀ x : k, ‖x‖ < ε → ψ x = 1
  g : G →* M k n
  gi : Function.Injective g
  hg : model g
  L : P k n →ₗ[k] k
  hL : ∃ x, mid x = x ∧ L x ≠ 0
  tail_zero : ∀ i : Fin (n-1), L (std (e (Inert.tail i))) = 0 ∧
    L (std (f (Inert.tail i))) = 0
  hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0
  H : Subgroup G
  hs : Hspec g L H
  α : Fin (n-1) → ℂ
  αne : ∀ i, α i ≠ 0
  z₀ : ℂ
  zne : z₀ ≠ 0
  s : ℂ
  sign : s = 1 ∨ s = -1
  r : G
  hr : MonoRep g (wStd hn) r

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
namespace Setup
variable (D : Setup k G n)

abbrev parG := parSub D.hg
abbrev un := IT.unip D.g
abbrev stab := Szero D.hg
abbrev stages := IT.stage D.g D.sc
abbrev xi := ζ D.hn D.g D.ψ D.L (fun _ => 1)

def diag (a : G) (i : Fin (n-1)) : k :=
  D.g a (e (Inert.tail i)) (e (Inert.tail i))

def weight (a : G) : ℂ :=
  (D.z₀ / (Real.sqrt D.q : ℂ)^3) ^ D.ord (D.g a (e (lo D.hn)) (e (lo D.hn))) *
    ∏ i : Fin (n-1), (D.α i / (D.q : ℂ)^(2*n-2*i.val-1)) ^ D.ord (blockDet D.g a i)

def destWeight (a : G) : ℂ := ∏ i : Fin (n-1),
  (D.α i / (D.q : ℂ)^(n-1-i.val)) ^ D.ord (D.diag a i)

def spin (a : G) := Spin.value 1 (Spin.block D.hn (D.g a)) D.ord D.s
def val (a : G) : ℂ := by
  classical
  exact if h : ∃ c, D.spin a c then h.choose else 0

def chi (a : G) := D.val a * D.weight a
def out (a : G) := D.val a * D.destWeight a

def near (a : G) (ε : ℝ) := ∀ i j, ‖(D.g a - 1) i j‖ < ε

def smooth (v : G → ℂ) := ∃ ε : ℝ, 0 < ε ∧ ∀ a, D.near a ε → ∀ x, v (x*a) = v x
def src (v : G → ℂ) := (∀ a ∈ D.parG, ∀ x, v (a*x) = D.chi a * v x) ∧ D.smooth v
def dst (v : ↥D.H → ℂ) :=
   (∀ a : ↥D.H, Flag.upper D.g a → ∀ x, v (a*x) = D.out a * v x) ∧
   ∃ ε : ℝ, 0 < ε ∧ ∀ a : ↥D.H, D.near a ε → ∀ x, v (x*a) = v x

def S : Submodule ℂ (G → ℂ) :=
  Submodule.ofLinearComb {v | D.src v} ⟨0,⟨by simp,1,zero_lt_one,by simp⟩⟩ (by
    rintro v ⟨hv,ε,hε,hv'⟩ w ⟨hw,δ,hδ,hw'⟩ c d
    refine ⟨fun a ha x => ?_,min ε δ,lt_min hε hδ,fun a ha x => ?_⟩
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv a ha,hw a ha]
      ring
    simp only [Pi.add_apply,Pi.smul_apply,hv' a (fun i j => (ha i j).trans_le (min_le_left _ _)),
      hw' a (fun i j => (ha i j).trans_le (min_le_right _ _))])

abbrev rel := Avg.R (Avg.right G) (U D.g) D.xi D.S

theorem cov (v : ↥D.S) (a) (ha : a ∈ D.parG) (x) :
    v.val (a*x) = D.chi a * v.val x := (show D.src v.val from v.property).1 a ha x

theorem zeros (v : ↥D.S) (a) (ha : a ∈ D.parG) (x) (hx : v.val x = 0) :
    v.val (a*x) = 0 := by rw [D.cov v a ha,hx,mul_zero]

theorem sm (v : ↥D.S) : D.smooth v.val := (show D.src v.val from v.property).2

theorem ord_mul (x y : k) (hx : x ≠ 0) (hy : y ≠ 0) :
    D.ord (x*y) = D.ord x + D.ord y := D.sc.ord_mul hx hy

theorem spin_val {a c} (hc : D.spin a c) : D.val a = c := by
  have h : ∃ c, D.spin a c := ⟨c,hc⟩
  rw [val,dite_eq_left h]
  exact Spin.value_eq 1 _ one_ne_zero D.ord D.ord_mul D.s D.sign h.choose_spec hc

theorem spin_spec {a} (h : ∃ c, D.spin a c) : D.spin a (D.val a) := by
  rw [D.spin_val h.choose_spec]
  exact h.choose_spec

theorem spin_par (a) (ha : a ∈ D.parG) : ∃! c, D.spin a c := by
  obtain ⟨hd,hq⟩ := Spin.block_so D.hn D.hg ha
  exact Spin.unique 1 _ one_ne_zero hd hq D.ord D.ord_mul D.s D.sign

theorem xi_one : D.xi 1 = 1 := IT.zeta_one _ _ _ _ _ D.zero

theorem xi_mul (a) (ha : a ∈ D.un) (b) (hb : b ∈ D.un) :
    D.xi (a*b) = D.xi a * D.xi b := IT.zeta_mul _ _ _ _ _ D.add a ha b hb

theorem conj (h) (hh : h ∈ D.H) (u) (hu : u ∈ D.un) :
    h*u*h⁻¹ ∈ D.un ∧ D.xi (h*u*h⁻¹) = D.xi u :=
  IW.conjugate _ _ _ _ _ _ D.hZ D.hs h hh u hu

theorem hdiag (h) (hh : h ∈ D.H) : IW.Diag D.g h :=
  IW.middle_diag D.hg (IW.middle_of_H D.hg D.hs hh)

theorem tau (h) (hh : h ∈ D.H) (hb : Flag.upper D.g h) :
    (D.g h).BlockTriangular (τ n) := by
  apply IW.tau_tri D.hn D.hg (D.hdiag h hh)
  intro i l hno
  by_contra hne
  obtain ⟨r,hr,he⟩ := hb i l hne
  exact hno r hr he

end Setup
end TJ
