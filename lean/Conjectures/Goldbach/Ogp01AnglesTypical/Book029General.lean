import Conjectures.Goldbach.Ogp01AnglesTypical.Book009Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book019Typical
import Conjectures.Goldbach.Ogp01AnglesTypical.Book023Adjoint
import Conjectures.Goldbach.Ogp01AnglesTypical.Book028MeanFourth
import Conjectures.NegMoments.BdhUncenteredVarianceClosure
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- General.Link
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open GLPrime.Registry
open DM (Fourier)
variable {c₁ c₂ : ℕ → ℂ}
open Complex MeasureTheory DRMeasure
open DM (osc shift_term osc_norm)
variable {c d : ℕ → ℂ} {u₀ y₀ : ℝ}
open DirichletCharacter
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
variable [NeZero r] (ρ : DirichletCharacter ℂ M)
omit [NeZero Q] [NeZero q] in
theorem scaled_eq_coef (k : ℕ) (c : ℕ → ℂ) :
    tw α (scaled k c (DM.twist c ψ)) = coefR (combine (α,ψ)) k c := by
  funext n
  rw [tw,scaled,cross,coefR,combine_nat,wt,ofReal_pow,← Complex.conj_mul']
  simp only [normalized,DM.twist]
  ring
lemma row_LFunction (hs : 1 < s.re) :
    rowL α ρ s = (combine (α^2,ρ)).LFunction (2*s) := by
  have ht : 1 < (2*s).re := by simp;linarith
  have hv : Summable (LSeries.term (fun n : ℕ => combine (α^2,ρ) n) (2*s)) :=
    (combine (α^2,ρ)).LSeriesSummable_of_one_lt_re ht
  rw [rowL,DirichletCharacter.LFunction_eq_LSeries _ ht,LSeries,hv.tsum_eq_zero_add,
    LSeries.term_zero,zero_add]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n),combine_nat,
    MulChar.pow_apply' _ two_ne_zero,Nat.cast_succ (R:=ℂ),elem]
  ring
def regularizer (r : ℕ) (s : ℂ) := if r = 1 then 1 else 1-4/(2:ℂ)^(2*s)
omit [NeZero M] [NeZero r] [NeZero Q] in
lemma corr_eq (he : Enabled Q M r) (s : ℂ) :
    corr α r s = regularizer r s := by
  rcases he with ⟨rfl,_⟩|⟨rfl,_,rfl⟩
  · simp [corr,regularizer]
  have hv : α (2:ℕ) = 1 := by
    rw [show ((2:ℕ):ZMod 1) = 1 from Subsingleton.elim _ _,map_one]
  rw [corr,regularizer,ite_eq_right (show (2:ℕ) ≠ 1 from by decide),ite_eq_right (by decide : (2:ℕ) ≠ 1),hv]
  push_cast
  ring
end GLPrime.Eisen.General
end
end

-- General.Tied
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open GLPrime.Registry
open DM (Fourier)
variable {c₁ c₂ : ℕ → ℂ}
open Complex MeasureTheory DRMeasure
open DM (osc shift_term osc_norm)
variable {c d : ℕ → ℂ} {u₀ y₀ : ℝ}
open DirichletCharacter
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
variable [NeZero r] (ρ : DirichletCharacter ℂ M)
variable [NeZero N] 
  {μ : DirichletCharacter ℂ M}
  (hnm : N.Coprime (M*r)) (hQ : Q.Coprime (M*r))
  (hc : Source k ξ μ c) (hd : Source k ξ (μ*ρ) (DM.twist c ψ))
  (he : Enabled Q M r)
def Tied (k U : ℕ) (c : ℕ → ℂ) (β : DirichletCharacter ℂ P)
    (α : DirichletCharacter ℂ Q) (a : ℕ → ℂ) : Prop :=
  ∃ (z : ℂ) (r : ℕ), 1 ≤ ‖z‖ ∧ (r = 1 ∨ r = 2) ∧
    ∃ (B : ℕ) (_ : NeZero B) (γ : DirichletCharacter ℂ B),
      ∀ s : ℂ, 1 < s.re →
        LSeries (tw α a) s = z / (U:ℂ)^s * regularizer r s * γ.LFunction (2*s) *
          LSeries (coefR β k c) s
include hQ he hc hd
theorem tied :
    Tied k (M*r) c (combine (α,ψ)) α
      (seq hnm k (waveFun c) (waveFun (DM.twist c ψ)) (pickTest ρ r)) := by
  refine ⟨(width M r:ℂ) * α (M*r:ℕ),r,?_,Or.imp (fun h => h.1) (fun h => h.1) he,
    Q*M,inferInstance,combine (α^2,ρ),fun s hs => ?_⟩
  · have hu : ‖α (M*r:ℕ)‖ = 1 := α.unit_norm_eq_one (ZMod.unitOfCoprime (M*r) hQ.symm)
    rw [norm_mul,hu,mul_one,norm_natCast]
    exact_mod_cast width_pos M r
  rw [seq_L hnm α _ (hc.input r) (hd.input r) hs,selected_sum α ρ hnm hc hd hs,
    row_LFunction α ρ hs,corr_eq α he,scaled_eq_coef,
    split_power hc.weight _ (NeZero.ne (M*r))]
  have hm : (↑(M*r:ℕ):ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (M*r)
  field_simp
end GLPrime.Eisen.General
end
end

-- General.Pool
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ} [NeZero Q] [NeZero M]
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open GLPrime.Registry
open DM (Fourier)
variable {c₁ c₂ : ℕ → ℂ}
open Complex MeasureTheory DRMeasure
open DM (osc shift_term osc_norm)
variable {c d : ℕ → ℂ} {u₀ y₀ : ℝ}
open DirichletCharacter
variable [NeZero q] (ψ : DirichletCharacter ℂ q)
variable [NeZero r] (ρ : DirichletCharacter ℂ M)
variable [NeZero N]
  {μ : DirichletCharacter ℂ M}
  (hnm : N.Coprime (M*r)) (hQ : Q.Coprime (M*r))
  (hc : Source k ξ μ c) (hd : Source k ξ (μ*ρ) (DM.twist c ψ))
  (he : Enabled Q M r)
def reserve (L k : ℕ) (c : ℕ → ℂ) : Set (ℕ → ℂ) :=
  ⋃ N ∈ Set.Icc 1 L, ⋃ q ∈ Set.Icc 1 (L^2), ⋃ M ∈ Set.Icc 1 (2*(L*(L^2)^2)),
    ⋃ r ∈ Set.Icc 1 2, ⋃ (_ : NeZero q) (_ : NeZero M) (_ : NeZero r),
      ⋃ (ht : N.Coprime (M*r)) (ψ : DirichletCharacter ℂ q)
        (ρ : DirichletCharacter ℂ M) (u : (ZMod (M*r))ˣ),
      {seq ht k (waveFun c) (waveFun (DM.twist c ψ)) (pickTest ρ r),
       seq ht k (waveFun c) (waveFun (DM.twist c ψ)) (dual u (pickTest ρ r))}
lemma reserve_finite (L k : ℕ) (c : ℕ → ℂ) : (reserve L k c).Finite := by
  unfold reserve
  refine (Set.finite_Icc ..).biUnion fun N _ => (Set.finite_Icc ..).biUnion fun q _ =>
    (Set.finite_Icc ..).biUnion fun M _ => (Set.finite_Icc ..).biUnion fun r _ => ?_
  simp only [Set.finite_iUnion_of_subsingleton]
  intro hq hM hr ht
  exact Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
    (Set.finite_singleton _).insert _
def pool (L k : ℕ) (c : ℕ → ℂ) :=
  (reserve_finite L k c).toFinset.filter Tiny
lemma pool_tiny (ha : d ∈ pool L k c) : Tiny d := (mem_filter.mp ha).2
omit [NeZero Q] in
lemma pool_enter (u : (ZMod (M*r))ˣ) (hL : N ≤ L) (hq : q ≤ L^2)
    (hM : M ≤ 2*(L*(L^2)^2)) (hr' : r ≤ 2)
    (hc : Source k ξ μ c) (hd : Source k ξ (μ*ρ) (DM.twist c ψ))
     :
    seq hnm k (waveFun c) (waveFun (DM.twist c ψ)) (pickTest ρ r) ∈ pool L k c ∧
    seq hnm k (waveFun c) (waveFun (DM.twist c ψ)) (dual u (pickTest ρ r)) ∈ pool L k c := by
  have he (b : Cells (M*r) → ℂ) (hb : b = pickTest ρ r ∨ b = dual u (pickTest ρ r)) :
      seq hnm k (waveFun c) (waveFun (DM.twist c ψ)) b ∈ pool L k c := by
    rw [pool,mem_filter,Set.Finite.mem_toFinset]
    refine ⟨?_,tiny_seq hnm b (hc.input r) (hd.input r)⟩
    simp only [reserve,Set.mem_iUnion,Set.mem_insert_iff,Set.mem_singleton_iff]
    refine ⟨N,⟨NeZero.pos N,hL⟩,q,⟨NeZero.pos q,hq⟩,M,⟨NeZero.pos M,hM⟩,r,⟨NeZero.pos r,hr'⟩,
      inferInstance,inferInstance,inferInstance,hnm,ψ,ρ,u,?_⟩
    exact hb.imp (congrArg _) (congrArg _)
  exact ⟨he _ (Or.inl rfl),he _ (Or.inr rfl)⟩
end GLPrime.Eisen.General
end
end

-- General.Universal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.General
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open scoped MatrixGroups ModularForm UpperHalfPlane
open OGP
open DM (SL Label label lift)
open Rankin
open GLPrime.Registry (firstMod lastMod new_fibers)
variable {M L : ℕ}
open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup UpperHalfPlane
open ModularGroup (T S)
open DM (reduce trans trans_iff trans_eq)
variable {ξ : DirichletCharacter ℂ N} {G H : SL} {f g : ℍ → ℂ}
  {c d₀ a₀ j₀ : ℤ}
open ModularForm
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
variable (h : Q.Coprime M) (hn : N ∣ Q)
variable (hN : N.Coprime M)
variable (α : DirichletCharacter ℂ Q) (b₀ : Cells M → ℂ)
variable (hf : Input M k ξ f) (hg : Input M k ξ g)
open GLPrime.Registry
open DM (Fourier)
variable {c₁ c₂ : ℕ → ℂ}
open Complex MeasureTheory DRMeasure
open DM (osc shift_term osc_norm)
variable {c d : ℕ → ℂ} {u₀ y₀ : ℝ}
variable  {χL : DirichletCharacter ℂ L}
  (hc : Form L k χL c)
def maxLevel (L : ℕ) := 2*(L*(L^2)^2)*2
def Supported (L k : ℕ) (c : ℕ → ℂ) (β : DirichletCharacter ℂ P) : Prop :=
  ∃ (q Q U : ℕ), q ∈ Icc 1 (L^2) ∧ Q ∈ Icc 1 P ∧ U ∈ Icc 1 (maxLevel L) ∧
    P = Q*q ∧ ∃ (α : DirichletCharacter ℂ Q) (ψ : DirichletCharacter ℂ q), α.IsPrimitive ∧
      (∀ n : ℕ, β n = α n * ψ n) ∧ ∃ a ∈ pool L k c, ∃ b ∈ pool L k c,
        Mirror k Q U α a b ∧ Tied k U c β α a
include hc
theorem universal [NeZero P] (β : DirichletCharacter ℂ P) (hp : β.IsPrimitive) :
    Supported L k c β := by
  obtain ⟨Q,q,N,K,hP,hL,hN,hQ,hq⟩ := level_split hc.level (NeZero.pos P)
  subst P L
  have hp' := Nat.pos_of_ne_zero (NeZero.ne (Q*q))
  have hpQ : 0 < Q := Nat.pos_of_mul_pos_right hp'
  have hpq : 0 < q := Nat.pos_of_mul_pos_left hp'
  have hpN : 0 < N := Nat.pos_of_mul_pos_right hc.level
  have hpK : 0 < K := Nat.pos_of_mul_pos_left hc.level
  let _ : NeZero Q := ⟨hpQ.ne'⟩
  let _ : NeZero q := ⟨hpq.ne'⟩
  let _ : NeZero N := ⟨hpN.ne'⟩
  let _ : NeZero K := ⟨hpK.ne'⟩
  have hn : N ∣ Q := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hN
  have ht : Q.Coprime q :=
    hQ.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) K)
  have hk : N.Coprime K := (hQ.of_dvd_left hn).of_dvd_right (dvd_mul_right _ _)
  obtain ⟨⟨α,ψ⟩,rfl⟩ := (combine_bijective ht).surjective β
  obtain ⟨⟨ξ,ν⟩,rfl⟩ := (combine_bijective hk).surjective χL
  obtain ⟨M,r,hM,hr',hM₁,hM₂,hQ',he⟩ := fixed_split hpK hQ
  let _ : NeZero M := ⟨hM.ne'⟩
  let _ : NeZero r := ⟨hr'.ne'⟩
  have hu : N.Coprime (M*r) := hQ'.of_dvd_left hn
  have hv := hu.of_dvd_right (M.dvd_mul_right r)
  have h₁ := left_source (dvd_trans (dvd_mul_right _ _) hM₁) hv hc
  have h₂ := right_source ψ hM₁ hv hc
  let ρ := (ψ.changeLevel (dvd_trans
    (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2 ≠ 0)) K) hM₁))^2
  have hb : r ≤ 2 := by rcases he with ⟨hh,_⟩|⟨hh,_⟩ <;> omega
  have hq' := Nat.le_of_dvd (pow_pos hc.level 2) hq
  have hm : M ≤ 2*((N*K)*((N*K)^2)^2) := hM₂.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.le_mul_of_pos_left _ hpN) (Nat.pow_le_pow_left hq' _)))
  obtain ⟨ha,hb'⟩ := pool_enter ψ ρ hu (ZMod.unitOfCoprime Q hQ')
    (Nat.le_mul_of_pos_right _ hpK) hq' hm hb h₁ h₂
  have hpα := combine_primitive ψ α hp
  refine ⟨q,Q,M*r,mem_Icc.mpr ⟨hpq,hq'⟩,mem_Icc.mpr ⟨hpQ,Nat.le_mul_of_pos_right _ hpq⟩,
    mem_Icc.mpr ⟨Nat.mul_pos hM hr',Nat.mul_le_mul hm hb⟩,rfl,α,ψ,hpα,combine_nat ψ α,
    _,ha,_,hb',?_,?_⟩
  · exact mirror hQ' hn hu α (pickTest ρ r) (h₁.input r) (h₂.input r) hpα hN
      (pick_zero ρ he) (pick_dual_zero ρ he _)
  exact tied α ψ ρ hu hQ' h₁ h₂ he
end GLPrime.Eisen.General
end
end

-- Hybrid.Peel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
def shifts (k : ℕ) : Fin 4 → ℕ := ![0,2,2*(k-1),2*k]
theorem shifts_bound (k : ℕ) (i : Fin 4) : shifts k i ≤ 24*(k+1) := by
  fin_cases i <;> simp [shifts] <;> omega
theorem shifts_factor (hk : 2 ≤ k) (U : ℕ) (s : ℂ) :
    (2:ℂ)^(k+1:ℕ) * archD U k s = (U:ℂ)^s * factor (shifts k) s := by
  have he : s + ((↑(2*(k-1):ℕ)):ℂ)/2 = argR k s := by
    rw [argR,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one,Nat.cast_ofNat]
    ring
  have ht : s + ((↑(2*k:ℕ)):ℂ)/2 = argR k s+1 := by
    rw [argR,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hg := Adjoint.gammas k hk s
  rw [← Gammaℝ_mul_Gammaℝ_add_one,← Gammaℝ_mul_Gammaℝ_add_one (argR k s)] at hg
  rw [archD,arch,factor,Fin.prod_univ_four]
  simp only [show shifts k 0 = 0 from rfl,show shifts k 1 = 2 from rfl,
    show shifts k 2 = 2*(k-1) from rfl,show shifts k 3 = 2*k from rfl,ht,he,
    Nat.cast_zero,zero_div,add_zero,Nat.cast_ofNat,div_self (two_ne_zero : (2:ℂ) ≠ 0)]
  linear_combination (U:ℂ)^s * hg
def peel (k U : ℕ) (F : ℂ → ℂ) (s : ℂ) :=
  ((2:ℂ)^(k+1:ℕ) * (U:ℂ)^(-s) * F s) * (factor (shifts k) s)⁻¹
def swivel (k U : ℕ) (ω s : ℂ) :=
  (U:ℂ)^(1-2*s) * ω * transform (shifts k) (1/2-s)
variable [NeZero U]
lemma peel_diff (k U : ℕ) [NeZero U] (hd : Differentiable ℂ F) :
    Differentiable ℂ (peel k U F) := by
  have ht : Differentiable ℂ (fun s : ℂ => (U:ℂ)^(-s)) := by
    simp_rw [cpow_def_of_ne_zero Zag.q_ne]
    fun_prop
  exact (((differentiable_const _).mul ht).mul hd).mul (inv_factor_diff _)
lemma peel_finite (k U : ℕ) [NeZero U] (hg : Rankin.Growth F) : FiniteGrowth (peel k U F) := by
  have ht : Rankin.Growth (fun s : ℂ => (U:ℂ)^(-s)) := by
    apply Zag.modulus_order U (fun s => -s) 1 (by norm_num)
    intro s
    norm_num
    nlinarith [neg_le_abs s.re,abs_re_le_norm s,norm_nonneg s]
  obtain ⟨B,hB,hb⟩ := ((Rankin.growth_const ((2:ℂ)^(k+1:ℕ))).mul ht).mul hg
  have hv : FiniteGrowth (fun s => (2:ℂ)^(k+1:ℕ) * (U:ℂ)^(-s) * F s) := ⟨B,2,hB,hb⟩
  exact hv.mul (inv_factor_growth _)
lemma peel_right (hk : 2 ≤ k) (hs : 1 < s.re) (he : F s = archD U k s * x) :
    peel k U F s = x := by
  have ht : (U:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl Zag.q_ne)
  have hv := factor_ne (shifts k) (show 0 < s.re by linarith)
  rw [peel,he,cpow_neg]
  field_simp
  linear_combination x * shifts_factor hk U s
lemma peel_left (hk : 2 ≤ k) (he : F s = ω * archD U k (1-s) * x) :
    peel k U F s = swivel k U ω s * x := by
  rw [peel,he,swivel,transform,show 1/2+(1/2-s)=1-s by ring,
    show 1/2-(1/2-s) = s by ring,show (1:ℂ)-2*s = -s+(1-s) by ring,
    cpow_add _ _ Zag.q_ne]
  linear_combination (U:ℂ)^(-s) * ω * x * (factor (shifts k) s)⁻¹ * shifts_factor hk U (1-s)
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Multiplier
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable [NeZero U]
def Band (z : ℂ) := -(1/2:ℝ) ≤ z.re ∧ z.re ≤ 1/2
lemma swivel_diff (k : ℕ) (ω : ℂ) (hs : s.re ≤ 1/2) :
    DifferentiableAt ℂ (swivel k U ω) s := by
  have ht : Differentiable ℂ (fun z : ℂ => (U:ℂ)^(1-2*z)) := by
    simp_rw [cpow_def_of_ne_zero Zag.q_ne]
    fun_prop
  exact ((ht s).mul_const ω).mul ((transform_diff _ (z:=1/2-s) (by simp;linarith)).comp s
    ((differentiableAt_const _).sub differentiableAt_id))
lemma swivel_mid (k : ℕ) (hω : ‖ω‖ = 1) (hs : s.re = 1/2) :
    ‖swivel k U ω s‖ ≤ 1 := by
  have ht := transform_mid (shifts k) (1/2-s) (by simp [hs])
  have hU : (0:ℝ) < U := Nat.cast_pos.mpr (NeZero.pos U)
  rw [swivel,norm_mul,norm_mul,hω,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hU,
    show (1-2*s).re = 0 by simp [hs],Real.rpow_zero,mul_one,one_mul]
  simpa using ht
theorem swivel_bound (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (U : ℕ) [NeZero U] (ω : ℂ), ‖ω‖ = 1 →
      ∀ s : ℂ, Band s → ‖swivel k U ω s‖ ≤ B * (U:ℝ)^2 * (1+|s.im|)^4 := by
  obtain ⟨B,hB,h⟩ := transform_growth _ (shifts_bound k)
  refine ⟨B+1,by linarith,fun U _ ω hω s ⟨ha,hb⟩ => ?_⟩
  have hU : (1:ℝ) ≤ U := by exact_mod_cast (NeZero.pos U : 1 ≤ U)
  have hh := h (1/2-s.re) ⟨by linarith,by linarith⟩ (1/2-s) (by simp)
  simp only [sub_im,div_ofNat_im,one_im,zero_div,zero_sub,abs_neg] at hh
  have hx : (1-2*s).re ≤ (2:ℕ) := by simp;linarith
  rw [swivel,norm_mul,norm_mul,hω,mul_one,← ofReal_natCast,
    norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ) < U)]
  refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hU hx) hh (norm_nonneg _) (by positivity)).trans ?_
  rw [Real.rpow_natCast,← mul_assoc,mul_comm _ B]
  gcongr
  linarith
def Polynomial (F : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -(1/2:ℝ) ≤ z.re → z.re ≤ 3/2 →
    ‖F z‖ ≤ C*(1+|z.im|)^4
structure Bare (k U : ℕ) (c d : ℕ → ℂ) (F : ℂ → ℂ) (ω : ℂ) : Prop where
  diff : Differentiable ℂ F
  growth : Polynomial F
  unit : ‖ω‖ = 1
  main : ∀ s : ℂ, 1 < s.re → F s = LSeries c s
  flip : ∀ s : ℂ, s.re = -(1/2:ℝ) → F s = swivel k U ω s * LSeries d (1-s)
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Bare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable [NeZero U]
omit [NeZero U] in
theorem midpoint_bound (hd : Differentiable ℂ F) (hg : FiniteGrowth F) (hB : 0 ≤ B)
    (h₁ : ∀ s : ℂ, s.re = -(1/2:ℝ) → ‖F s‖ ≤ B*(1+|s.im|)^4)
    (h₂ : ∀ s : ℂ, s.re = 3/2 → ‖F s‖ ≤ B) : Polynomial F := by
  have hh : ∀ s : ℂ, s.re = -(1/2:ℝ) → ‖F s‖ ≤ B*2^4*‖s+2‖^4 := by
    intro s hs
    have hx : 1+|s.im| ≤ 2*‖s+2‖ := by
      have h := abs_im_le_norm (s+2)
      simp at h
      linarith [slope_size hs.ge]
    rw [mul_assoc,← mul_pow]
    apply (h₁ s hs).trans
    gcongr
  have hr : ∀ s : ℂ, s.re = 3/2 → ‖F s‖ ≤ B*2^4*‖s+2‖^4 := by
    intro s hs
    refine (h₂ _ hs).trans ((le_mul_of_one_le_right hB (by norm_num : (1:ℝ) ≤ 2^4)).trans ?_)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (slope_size (by linarith)))
  refine ⟨B*2^4*4^4,by positivity,fun z ha hb => (maximum hd hg 4 hh hr ha hb).trans ?_⟩
  have ht : ‖z+2‖ ≤ 4*(1+|z.im|) := by
    have h := norm_le_abs_re_add_abs_im (z+2)
    simp only [add_re,add_im,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,add_zero,abs_of_pos (show 0 < z.re+2 by linarith)] at h
    linarith [abs_nonneg z.im]
  rw [mul_assoc (B*2^4),← mul_pow]
  gcongr
theorem bare (hk : 2 ≤ k) (h : Reflect U k (LSeries c) (LSeries d)) (hc : Tiny c) (hd : Tiny d) :
    ∃ (F : ℂ → ℂ) (ω : ℂ), Bare k U c d F ω := by
  obtain ⟨F,ω,hf,hg,hω,hh⟩ := h
  have h₁ (s : ℂ) (hs : 1 < s.re) : peel k U F s = LSeries c s :=
    peel_right hk hs (hh _ hs).1
  have h₂ (s : ℂ) (hs : s.re = -(1/2:ℝ)) :
      peel k U F s = swivel k U ω s * LSeries d (1-s) := by
    apply peel_left hk
    have ht := (hh (1-s) (by simp [hs])).2
    rwa [sub_sub_cancel] at ht
  refine ⟨_,_,peel_diff k U hf,?_,hω,h₁,h₂⟩
  obtain ⟨B,hB,hb⟩ := Adjoint.bound_series c (hc.sum (by norm_num : 1 < (3/2:ℂ).re))
  obtain ⟨D,hD,hd'⟩ := Adjoint.bound_series d (hd.sum (by norm_num : 1 < (3/2:ℂ).re))
  obtain ⟨A,hA,ha⟩ := swivel_bound k
  have hA₀ : 0 < A := by linarith
  apply midpoint_bound (peel_diff k U hf) (peel_finite k U hg)
    (show 0 ≤ A * (U:ℝ)^2 * D+B by positivity)
  · intro s hs
    rw [h₂ s hs,norm_mul]
    refine (mul_le_mul (ha U ω hω s ⟨hs.ge,by linarith⟩)
      (hd' (1-s) (by simp [hs];norm_num)) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_right_comm _ _ D]
    gcongr
    linarith
  · intro s hs
    rw [h₁ s (by linarith)]
    exact (hb s hs).trans (le_add_of_nonneg_left (by positivity))
omit [NeZero U] in
theorem bare_of_mirror {α : DirichletCharacter ℂ Q} [NeZero Q] [NeZero M]
    (hk : 2 ≤ k) (h : Mirror k Q M α c d) (hc : Tiny c) (hd : Tiny d) :
    ∃ (F : ℂ → ℂ) (ω : ℂ), Bare k ((Q*M)^2) (Rankin.tw α c) (Rankin.tw α⁻¹ d) F ω :=
  bare hk h (hc.twist _) (hd.twist _)
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Packet
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
structure BoundedStrip (a b : ℝ) (F : ℂ → ℂ) : Prop where
  diff : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ F z
  est : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc a b → ‖F z‖ ≤ C*(1+|z.im|)^4
def localize (X : ℝ) (w : ℂ) (F : ℂ → ℂ) (z : ℂ) :=
  bump (Real.log X) 0 z * F (w+z)
def moved (X : ℝ) (w : ℂ) (F : ℂ → ℂ) (σ : ℝ) :=
  verticalInt (divAtZero (localize X w F)) (σ-w.re)
lemma localize_zero (X : ℝ) (w : ℂ) (F : ℂ → ℂ) :
    localize X w F 0 = F w := by simp [localize,bump]
lemma BoundedStrip.local_diff (h : BoundedStrip a b F) (X : ℝ) (w z : ℂ)
    (hz : z.re ∈ Icc (a-w.re) (b-w.re)) : DifferentiableAt ℂ (localize X w F) z := by
  have hh : (w+z).re ∈ Icc a b := by rw [add_re];constructor <;> linarith [hz.1,hz.2]
  exact (bump_diff _ _ z).mul ((h.diff _ hh).comp z (differentiableAt_const w |>.add differentiableAt_id))
lemma plus_price (x y : ℝ) : 1+|x+y| ≤ (1+|x|)*(1+|y|) := by
  nlinarith [abs_add_le x y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]
lemma BoundedStrip.local_est (h : BoundedStrip a b F) (X : ℝ) (w : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re ∈ Icc (a-w.re) (b-w.re) →
      ‖localize X w F z‖ ≤ C * majorant 4 z.im := by
  obtain ⟨B,hB,hb⟩ := h.est
  obtain ⟨D,hd⟩ := (isCompact_Icc (a:=a-w.re) (b:=b-w.re)).exists_bound_of_continuousOn
    (f:=fun x : ℝ => Real.exp (x^2/2+x*Real.log X)) (by fun_prop)
  refine ⟨|D| * B*(1+|w.im|)^4,by positivity,fun z hz => ?_⟩
  have he : Real.exp (z.re^2/2+z.re*Real.log X) ≤ |D| := by
    simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using (hd _ hz).trans (le_abs_self _)
  have hh : (w+z).re ∈ Icc a b := by rw [add_re];constructor <;> linarith [hz.1,hz.2]
  have hv := (hb _ hh).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show 1+|(w+z).im| ≤ (1+|w.im|)*(1+|z.im|) from
      plus_price w.im z.im) 4) hB)
  rw [localize,norm_mul,bump_norm]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right he (gauss_pos _).le) hv (norm_nonneg _)
    (mul_nonneg (abs_nonneg _) (gauss_pos _).le)).trans_eq ?_
  rw [majorant]
  ring
theorem BoundedStrip.cauchy (h : BoundedStrip a b F) (X : ℝ) (ha : a < w.re) (hb : w.re < b) :
    moved X w F b = moved X w F a + 2*(π:ℂ)*F w := by
  obtain ⟨C,_,hc⟩ := h.local_est X w
  rw [moved,moved,crossed (sub_neg.mpr ha) (sub_pos.mpr hb) (h.local_diff X w) hc,localize_zero]
lemma Bare.strip (h : Bare k U c d F ω) : BoundedStrip (-(1/2)) (3/2) F := by
  obtain ⟨C,hC,hc⟩ := h.growth
  exact ⟨fun z _ => h.diff z,C,hC,fun z hz => hc z hz.1 hz.2⟩
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Move
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
lemma BoundedStrip.integrable (h : BoundedStrip a b F) (X : ℝ) (w : ℂ)
    (hσ : σ ∈ Icc a b) (hn : σ ≠ w.re) :
    Integrable (fun u => divAtZero (localize X w F) (line (σ-w.re) u)) := by
  obtain ⟨C,_,hc⟩ := h.local_est X w
  have he : σ-w.re ∈ Icc (a-w.re) (b-w.re) :=
    ⟨sub_le_sub hσ.1 (le_refl w.re),sub_le_sub hσ.2 (le_refl w.re)⟩
  exact div_int (sub_ne_zero.mpr hn) (fun z hz => h.local_diff _ _ z (hz.symm ▸ he))
    (fun z hz => hc z (hz.symm ▸ he))
lemma BoundedStrip.move (h : BoundedStrip a b F) (X : ℝ) (hab : a ≤ b)
    (hw : w.re < a ∨ b < w.re) : moved X w F a = moved X w F b := by
  obtain ⟨C,hC,hc⟩ := h.local_est X w
  let m := min |a-w.re| |b-w.re|
  have hm : 0 < m := lt_min (abs_pos.mpr (by rcases hw with h|h <;> linarith))
    (abs_pos.mpr (by rcases hw with h|h <;> linarith))
  have hr (z : ℂ) (hz : z.re ∈ uIcc (a-w.re) (b-w.re)) : m ≤ ‖z‖ := by
    rw [uIcc_of_le (sub_le_sub hab (le_refl w.re))] at hz
    refine le_trans ?_ (abs_re_le_norm z)
    rcases hw with h|h
    · refine (min_le_left _ _).trans ?_
      rw [abs_of_pos (by linarith : 0 < a-w.re)]
      exact hz.1.trans (le_abs_self _)
    · refine (min_le_right _ _).trans ?_
      rw [abs_of_neg (by linarith : b-w.re < 0)]
      exact (neg_le_neg hz.2).trans (neg_le_abs _)
  apply contour (C:=C/m) (k:=4)
  · intro z hz
    have hn := norm_pos_iff.mp (hm.trans_le (hr z hz))
    rw [uIcc_of_le (sub_le_sub hab (le_refl w.re))] at hz
    exact (h.local_diff X w z hz).div differentiableAt_id hn
  intro z hz
  have hh := hr z hz
  rw [uIcc_of_le (sub_le_sub hab (le_refl w.re))] at hz
  have he := hc z hz
  rw [divAtZero,norm_div,div_mul_eq_mul_div]
  exact div_le_div₀ ((norm_nonneg _).trans he) he hm hh
lemma moved_split (X : ℝ) (w : ℂ) (σ : ℝ) (F G : ℂ → ℂ)
    (hf : Integrable (fun u => divAtZero (localize X w F) (line (σ-w.re) u)))
    (hg : Integrable (fun u => divAtZero (localize X w G) (line (σ-w.re) u))) :
    moved X w F σ = moved X w G σ + moved X w (F-G) σ := by
  have he (u : ℝ) :
      divAtZero (localize X w (F-G)) (line (σ-w.re) u) =
      divAtZero (localize X w F) (line (σ-w.re) u) -
        divAtZero (localize X w G) (line (σ-w.re) u) := by
    simp [divAtZero,localize,mul_sub,sub_div]
  simp only [moved,verticalInt,he,integral_sub hf hg]
  abel
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Pieces
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
def part (N : ℕ) (c : ℕ → ℂ) (s : ℂ) :=
  ∑ n ∈ Finset.Icc 1 N, LSeries.term c s n
def rest (N : ℕ) (c : ℕ → ℂ) (s : ℂ) :=
  LSeries c s - part N c s
def turn (k U : ℕ) (ω : ℂ) (F : ℂ → ℂ) (s : ℂ) :=
  swivel k U ω s * F (1-s)
theorem part_diff (N : ℕ) (c : ℕ → ℂ) : Differentiable ℂ (part N c) := by
  intro z
  exact DifferentiableAt.fun_sum fun n _ => (LSeries.hasDerivAt_term c n z).differentiableAt
lemma part_bd (N : ℕ) (c : ℕ → ℂ) (hs : 0 ≤ s.re) :
    ‖part N c s‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖c n‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
  have hh := (Finset.mem_Icc.mp hn).1
  rw [LSeries.norm_term_eq,ite_eq_right (show n ≠ 0 by omega)]
  exact div_le_self (norm_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hh : 1 ≤ (n:ℝ)) hs)
lemma part_strip (N : ℕ) (c : ℕ → ℂ) (ha : 0 ≤ a) :
    BoundedStrip a b (part N c) := by
  refine ⟨fun z _ => part_diff N c z,(∑ n ∈ Finset.Icc 1 N, ‖c n‖),sum_nonneg (fun _ _ => norm_nonneg _),fun z hz => ?_⟩
  exact (part_bd N c (ha.trans hz.1)).trans (le_mul_of_one_le_right
    (sum_nonneg fun _ _ => norm_nonneg _) (one_le_pow₀ (by simp)))
theorem turn_strip (N : ℕ) (c : ℕ → ℂ) (k U : ℕ) [NeZero U] (hω : ‖ω‖ = 1) :
    BoundedStrip (-(1/2)) (1/2) (turn k U ω (part N c)) := by
  obtain ⟨B,hB,hb⟩ := swivel_bound k
  let C := ∑ n ∈ Finset.Icc 1 N, ‖c n‖
  have hC : 0 ≤ C := sum_nonneg fun _ _ => norm_nonneg _
  have hB₀ : 0 < B := by linarith
  refine ⟨?_,B*(U:ℝ)^2*C,by positivity,fun z hz => ?_⟩
  · intro z hz
    exact (swivel_diff k ω hz.2).mul ((part_diff N c (1-z)).comp z
      ((differentiableAt_const _).sub differentiableAt_id))
  rw [turn,norm_mul,mul_right_comm _ C]
  exact mul_le_mul (hb _ _ hω _ hz) (part_bd N c (by simp;linarith [hz.2]))
    (norm_nonneg _) (by positivity)
lemma moved_eq (X : ℝ) (w : ℂ) (σ : ℝ) (he : ∀ s : ℂ, s.re = σ → F s = G s) :
    moved X w F σ = moved X w G σ := by
  simp only [moved,verticalInt,divAtZero,localize]
  exact integral_congr_ae (.of_forall fun u => by dsimp only; rw [he _ (by simp)])
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Approximate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
theorem Bare.right_eq (h : Bare k U c d F ω) (X : ℝ) (N : ℕ) (ha : 0 ≤ a)
    (hw : w.re < a) (ha' : a ≤ 3/2) :
    moved X w F (3/2) = moved X w (part N c) a + moved X w (rest N c) (3/2) := by
  have hb : 3/2 ≠ w.re := (hw.trans_le ha').ne'
  have hp : BoundedStrip a (3/2) (part N c) := part_strip _ _ ha
  rw [moved_split X w _ F (part N c) (h.strip.integrable X w (by constructor <;> norm_num) hb)
    (hp.integrable X w (right_mem_Icc.mpr ha') hb),← hp.move X ha' (Or.inl hw)]
  congr 1
  exact moved_eq _ _ _ fun s hs => by rw [Pi.sub_apply,rest,h.main _ (by rw [hs];norm_num)]
theorem Bare.left_eq [NeZero U] (h : Bare k U c d F ω) (X : ℝ) (N : ℕ)
    (hw : 1/2 < w.re) :
    moved X w F (-(1/2)) = moved X w (turn k U ω (part N d)) (1/2) +
      moved X w (turn k U ω (rest N d)) (-(1/2)) := by
  have hb : -(1/2) ≠ w.re := by linarith
  have hp := turn_strip N d k U h.unit
  have hx := Set.left_mem_Icc.mpr (by norm_num : -(1/2:ℝ) ≤ 1/2)
  have h1 := moved_split X w (-(1/2)) F (turn k U ω (part N d))
    (h.strip.integrable X w (by constructor <;> norm_num) hb) (hp.integrable X w hx hb)
  have h2 : moved X w (F-turn k U ω (part N d)) (-(1/2)) =
      moved X w (turn k U ω (rest N d)) (-(1/2)) := by
    apply moved_eq
    intro s hs
    simp only [Pi.sub_apply,turn,h.flip s hs,rest,mul_sub]
  exact h1.trans (congrArg₂ (· + ·) (hp.move X (by norm_num) (Or.inr hw)) h2)
theorem Bare.formula [NeZero U] (h : Bare k U c d F ω) (X : ℝ) (N : ℕ)
    (hw : 1/2 < w.re) (ha : w.re < a) (ha' : a ≤ 3/2) :
    2 * (π:ℂ) * F w =
      (moved X w (part N c) a + moved X w (rest N c) (3/2)) -
      (moved X w (turn k U ω (part N d)) (1/2) +
      moved X w (turn k U ω (rest N d)) (-(1/2))) := by
  rw [← h.right_eq X N (by linarith) ha ha',← h.left_eq X N hw,
    h.strip.cauchy X (by linarith) (by linarith : w.re < 3/2),add_sub_cancel_left]
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Blur
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
structure Pulse (f : ℝ → ℂ) : Prop where
  cont : Continuous f
  bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, ‖f x‖ ≤ C
def blur (f : ℝ → ℂ) (t : ℝ) :=
  ∫ v : ℝ, majorant 4 v * ‖f (t+v)‖^2
def budget := 1 + ∫ v : ℝ, majorant 4 v
lemma budget_pos : 0 < budget := add_pos_of_pos_of_nonneg one_pos (integral_nonneg (majorant_nonneg _))
lemma blur_nn (f : ℝ → ℂ) (t : ℝ) : 0 ≤ blur f t :=
  integral_nonneg fun v => mul_nonneg (majorant_nonneg _ v) (sq_nonneg _)
lemma Pulse.int (h : Pulse f) (n : ℕ) (t : ℝ) :
    Integrable fun v => majorant 4 v * ‖f (t+v)‖^n := by
  obtain ⟨C,hC,hc⟩ := h.bd
  have hv : Continuous (fun v => majorant 4 v * ‖f (t+v)‖^n) := by
    have := h.cont
    have := gauss_cont
    unfold majorant
    fun_prop
  refine ((majorant_int 4).mul_const (C^n)).mono' hv.aestronglyMeasurable (.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (majorant_nonneg _ v) (by positivity))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hc _) _) (majorant_nonneg _ v)
lemma Pulse.variance (h : Pulse f) (t : ℝ) :
    (∫ v : ℝ, majorant 4 v * ‖f (t+v)‖)^2 ≤ budget * blur f t := by
  let U := fun v => majorant 4 v * ‖f (t+v)‖
  let V := fun v => majorant 4 v * ‖f (t+v)‖^2
  have hi : Integrable U := by simpa only [pow_one] using h.int 1 t
  have hj : Integrable V := h.int 2 t
  let E := ∫ v, U v
  have he : (∫ v : ℝ, (2*E*budget) * U v) ≤
      ∫ v : ℝ, E^2*majorant 4 v + budget^2*V v := by
    refine integral_mono (hi.const_mul _) (((majorant_int 4).const_mul _).add (hj.const_mul _))
      (fun v => ?_)
    change (2*E*budget)*U v ≤ E^2*majorant 4 v + budget^2*V v
    unfold U V
    nlinarith only [mul_nonneg (majorant_nonneg 4 v) (sq_nonneg (E-budget*‖f (t+v)‖))]
  rw [integral_add ((majorant_int 4).const_mul _) (hj.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at he
  change 2*E*budget * E ≤ E^2 * (∫ v, majorant 4 v) + budget^2 * blur f t at he
  change E^2 ≤ budget * blur f t
  apply le_of_mul_le_mul_left _ budget_pos
  have hh : (∫ v, majorant 4 v) = budget - 1 := by unfold budget;ring
  rw [hh] at he
  nlinarith only [he,sq_nonneg E]
lemma Pulse.weighted (h : Pulse f) {G : ℝ → ℂ} (hA : 0 ≤ A)
    (hG : ∀ v, ‖G v‖ ≤ A * (majorant 4 v * ‖f (t+v)‖)) :
    ‖∫ v, G v‖^2 ≤ A^2 * (budget * blur f t) := by
  have hh := h.int 1 t
  simp only [pow_one] at hh
  have hq := norm_integral_le_of_norm_le (hh.const_mul A) (.of_forall hG)
  rw [integral_const_mul] at hq
  exact (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans (by
    rw [mul_pow];exact mul_le_mul_of_nonneg_left (h.variance t) (sq_nonneg _))
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Samples
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
def nearSum (N : ℕ) (c : ℕ → ℂ) (σ t : ℝ) := part N c (line σ t)
def farSum (N : ℕ) (c : ℕ → ℂ) (t : ℝ) := rest N c (line (3/2) t)
def revertTime (f : ℝ → ℂ) (t : ℝ) := f (-t)
lemma Pulse.neg_time (hf : Pulse f) : Pulse (revertTime f) := by
  obtain ⟨C,hC,hc⟩ := hf.bd
  exact ⟨hf.cont.comp continuous_neg,C,hC,fun t => hc (-t)⟩
lemma near_pulse (N : ℕ) (c : ℕ → ℂ) (hσ : 0 ≤ σ) : Pulse (nearSum N c σ) := by
  refine ⟨(part_diff N c).continuous.comp (line_cont σ),
    (∑ n ∈ Finset.Icc 1 N, ‖c n‖),sum_nonneg (fun _ _ => norm_nonneg _),fun t => ?_⟩
  exact part_bd N c (by simpa using hσ)
theorem series_diff (hc : Tiny c) (hs : 1 < s.re) : DifferentiableAt ℂ (LSeries c) s := by
  have hh : LSeries.abscissaOfAbsConv c ≤ (↑(1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun z hz => hc.sum hz)
  exact (LSeries_hasDerivAt (hh.trans_lt (EReal.coe_lt_coe_iff.mpr hs))).differentiableAt
lemma far_pulse (N : ℕ) (hc : Tiny c) : Pulse (farSum N c) := by
  obtain ⟨B,hb,h⟩ := Adjoint.bound_series c (hc.sum (by norm_num : 1 < (3/2:ℂ).re))
  obtain ⟨D,hd,h'⟩ := (near_pulse N c (by norm_num : (0:ℝ) ≤ 3/2)).bd
  refine ⟨?_,B+D,by positivity,fun t => (norm_sub_le _ _).trans
    (add_le_add (h _ (line_re _ t)) (h' t))⟩
  have h₀ : Continuous (fun t => LSeries c (line (3/2) t)) :=
    continuous_iff_continuousAt.mpr fun t => (series_diff hc
      (by simp;norm_num : 1 < (line (3/2) t).re)).continuousAt.comp (line_cont _).continuousAt
  exact h₀.sub (near_pulse N c (by norm_num : (0:ℝ) ≤ 3/2)).cont
theorem plus_line (w : ℂ) (σ v : ℝ) :
    w + line (σ-w.re) v = line σ (w.im+v) := by
  apply Complex.ext <;> simp
theorem neg_line (σ t : ℝ) : 1-line σ t = line (1-σ) (-t) := by
  apply Complex.ext <;> simp
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.VerticalEstimate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
lemma base_bound (hw : δ ≤ |σ-w.re|) (w' : ℝ) :
    δ ≤ ‖line (σ-w.re) w'‖ := hw.trans (by simpa using abs_re_le_norm (line (σ-w.re) w'))
lemma bump_base (hX : 0 < X) (hs : |σ| ≤ 2) (v : ℝ) :
    ‖bump (Real.log X) 0 (line σ v)‖ ≤ Real.exp 2 * X^σ * gauss v := by
  rw [bump_norm,line_re,line_im,Real.rpow_def_of_pos hX,← Real.exp_add]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at h₁
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (gauss_pos _).le
def pointCost (δ : ℝ) := Real.exp 2 / δ
lemma line_bound (F : ℂ → ℂ) (hX : 0 < X) (hδ : 0 < δ)
    (hw : δ ≤ |σ-w.re|) (hs : |σ-w.re| ≤ 2) (hA : 0 ≤ A) (v : ℝ)
    (hF : X^(σ-w.re) * ‖F (line σ (w.im+v))‖ ≤ A * (1+|v|)^4 * ‖f (w.im+v)‖) :
    ‖divAtZero (localize X w F) (line (σ-w.re) v)‖ ≤
      (pointCost δ*A)*(majorant 4 v*‖f (w.im+v)‖) := by
  rw [divAtZero,norm_div,localize,norm_mul,plus_line]
  have hg := gauss_pos v
  refine (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_right (bump_base hX hs v) (norm_nonneg _)) hδ (base_bound hw v)).trans ?_
  unfold pointCost majorant
  convert mul_le_mul_of_nonneg_left hF
    (by positivity : 0 ≤ Real.exp 2*gauss v/δ) using 1 <;> ring
lemma Pulse.estimate (hf : Pulse f) (F : ℂ → ℂ) (hX : 0 < X) (hδ : 0 < δ)
    (hw : δ ≤ |σ-w.re|) (hs : |σ-w.re| ≤ 2) (hA : 0 ≤ A)
    (hF : ∀ v : ℝ, X^(σ-w.re) * ‖F (line σ (w.im+v))‖ ≤ A * (1+|v|)^4 * ‖f (w.im+v)‖) :
    ‖moved X w F σ‖^2 ≤ (pointCost δ*A)^2 * (budget * blur f w.im) :=
  hf.weighted (by unfold pointCost;positivity : 0 ≤ pointCost δ * A) fun v =>
    line_bound F hX hδ hw hs hA v (hF v)
theorem Pulse.straight (hf : Pulse f) (hX : 0 < X) (hδ : 0 < δ)
    (hw : δ ≤ σ-w.re) (hs : σ-w.re ≤ 2) (hA : X^(σ-w.re) ≤ A)
    (he : ∀ v : ℝ, F (line σ v) = f v) :
    ‖moved X w F σ‖^2 ≤ (pointCost δ*A)^2 * (budget * blur f w.im) := by
  have ha : 0 ≤ A := (Real.rpow_pos_of_pos hX _).le.trans hA
  have hz := abs_of_pos (hδ.trans_le hw)
  refine hf.estimate F hX hδ (by rwa [hz]) (by rwa [hz]) ha (fun v => ?_)
  rw [he]
  exact mul_le_mul_of_nonneg_right (hA.trans (le_mul_of_one_le_right ha
    (one_le_pow₀ (by simp)))) (norm_nonneg _)
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.DualEstimate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
def Enough (k : ℕ) (R B : ℝ) := 1 ≤ B ∧ ∀ (U : ℕ) [NeZero U] (ω : ℂ), ‖ω‖ = 1 →
  ∀ (X t : ℝ), (U:ℝ)*(1+|t|)^2 ≤ R*X →
    ∀ v : ℝ, ‖swivel k U ω (line (-(1/2)) (t+v))‖ ≤ B * X^2 * (1+|v|)^4
lemma enough (k : ℕ) (R : ℝ) : ∃ B, Enough k R B := by
  obtain ⟨C,hC,hc⟩ := swivel_bound k
  have hC' : 0 < C := by linarith
  refine ⟨C*R^2+1,by nlinarith [mul_nonneg hC'.le (sq_nonneg R)],fun U _ ω ho X t hX v => ?_⟩
  have hh := hc U ω ho (line (-(1/2)) (t+v)) (by simp [Band])
  rw [line_im] at hh
  have h₁ : (U:ℝ)^2 * (1+|t|)^4 ≤ R^2*X^2 := by
    simpa only [mul_pow,← pow_mul,show 2*2 = 4 by decide] using pow_le_pow_left₀ (by positivity) hX 2
  refine (hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (plus_price t v) 4)
    (by positivity))).trans ?_
  rw [mul_pow,← mul_assoc,mul_assoc C]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h₁ hC'.le).trans
    (by rw [← mul_assoc];gcongr;linarith)) (by positivity)
lemma Pulse.reflect_mid [NeZero U] (hf : Pulse (revertTime f)) (hX : 1 ≤ X)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hw : w.re = 1/2+δ) (hA : 1 ≤ A)
    (he : ∀ v : ℝ, F (line (1/2) v) = f v) (ho : ‖ω‖ = 1) (k : ℕ) :
    ‖moved X w (turn k U ω F) (1/2)‖^2 ≤ (pointCost δ*A)^2 * (budget * blur (revertTime f) w.im) := by
  have hx := zero_lt_one.trans_le hX
  have hy : 1/2-w.re = -δ := by linarith
  refine hf.estimate _ hx hδ (by rw [hy,abs_neg,abs_of_pos hδ])
    (by rw [hy,abs_neg,abs_of_pos hδ];linarith) (by linarith) (fun v => ?_)
  rw [turn,norm_mul,neg_line,show (1:ℝ)-1/2=1/2 by norm_num,he,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [hy]
  refine ((mul_le_of_le_one_left (norm_nonneg _)
    (Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith : -δ ≤ 0))).trans
      (swivel_mid k ho (line_re _ _))).trans ?_
  exact one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ (by simp))
lemma Pulse.reflect_left [NeZero U] (hf : Pulse (revertTime f)) (hX : 1 ≤ X)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/4) (hw : w.re = 1/2+δ)
    (he : ∀ v : ℝ, F (line (3/2) v) = f v) (ho : ‖ω‖ = 1)
    (hB : Enough k R B) (hu : (U:ℝ)*(1+|w.im|)^2 ≤ R*X) (hA : B*X ≤ A) :
    ‖moved X w (turn k U ω F) (-(1/2))‖^2 ≤
      (pointCost δ*A)^2 * (budget * blur (revertTime f) w.im) := by
  have hx := zero_lt_one.trans_le hX
  have hb : 0 < B := zero_lt_one.trans_le hB.1
  have hy : -(1/2)-w.re = -1-δ := by linarith
  have ht : |-(1/2)-w.re| = 1+δ := by rw [abs_of_neg (by linarith)];linarith
  refine hf.estimate _ hx hδ (by linarith) (by linarith) ((mul_pos hb hx).le.trans hA) (fun v => ?_)
  rw [turn,norm_mul,neg_line,show (1:ℝ)- -(1/2)=3/2 by norm_num,he,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hh : X^(-(1/2)-w.re) ≤ X⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  refine (mul_le_mul hh (hB.2 U ω ho X w.im hu v) (norm_nonneg _) (by positivity)).trans ?_
  rw [show X⁻¹*(B*X^2*(1+|v|)^4) = B*X*(1+|v|)^4 by field_simp]
  exact mul_le_mul_of_nonneg_right hA (by positivity)
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Pointwise
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
def shortTime (δ : ℝ) := 1/2 + 2*δ
def envelope (δ X : ℝ) (N : ℕ) (c d : ℕ → ℂ) (t : ℝ) :=
  blur (nearSum N c (shortTime δ)) t + X^2 * blur (farSum N c) t +
  (blur (revertTime (nearSum N d (1/2))) t + X^2 * blur (revertTime (farSum N d)) t)
def price (δ B X : ℝ) := (pointCost δ * (B * X^δ))^2 * budget
lemma four_way {x₁ x₂ x₃ x₄ y : ℂ} (h : 2*(π:ℂ)*y = (x₁+x₂)-(x₃+x₄)) :
    ‖y‖^2 ≤ ‖x₁‖^2+‖x₂‖^2+(‖x₃‖^2+‖x₄‖^2) := by
  have h1 : 2 * ‖y‖ ≤ ‖x₁‖+‖x₂‖+(‖x₃‖+‖x₄‖) := by
    calc
      _ ≤ ‖2*(π:ℂ)*y‖ := by
        rw [norm_mul,norm_mul,norm_real,Real.norm_of_nonneg Real.pi_pos.le,
          show ‖(2:ℂ)‖ = 2 by norm_num]
        gcongr
        linarith [Real.pi_gt_three]
      _ ≤ _ := by rw [h];exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
  nlinarith only [pow_le_pow_left₀ (by positivity) h1 2,sq_nonneg (‖x₁‖-‖x₂‖),
    sq_nonneg (‖x₃‖-‖x₄‖),sq_nonneg (‖x₁‖+‖x₂‖-(‖x₃‖+‖x₄‖))]
theorem Bare.pointwise [NeZero U] (h : Bare k U c d F ω) (N : ℕ)
    (hc : Tiny c) (hd : Tiny d) (hX : 1 ≤ X) (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (hw : w.re = 1/2+δ) (hB : Enough k R B) (hu : (U:ℝ)*(1+|w.im|)^2 ≤ R*X) :
    ‖F w‖^2 ≤ price δ B X * envelope δ X N c d w.im := by
  have hx := zero_lt_one.trans_le hX
  have ha : 0 ≤ shortTime δ := by unfold shortTime;linarith
  have hh : w.re < shortTime δ := by unfold shortTime;linarith
  have ht : shortTime δ ≤ 3/2 := by unfold shortTime;linarith
  have hy := Real.one_le_rpow hX hδ.le
  have h₁ := (near_pulse N c ha).straight (F:=part N c) hx hδ
    (show δ ≤ shortTime δ-w.re by unfold shortTime;linarith)
    (by linarith) (show X^(shortTime δ-w.re) ≤ B * X^δ by
      rw [show shortTime δ-w.re=δ by unfold shortTime;linarith]
      exact le_mul_of_one_le_left (by positivity) hB.1) (fun _ => rfl)
  have hb := one_le_mul_of_one_le_of_one_le hB.1 hy
  have h₂ := (far_pulse N hc).straight (F:=rest N c) hx hδ
    (show δ ≤ 3/2-w.re by linarith) (by linarith)
    (show X^(3/2-w.re) ≤ B * X^δ * X by
      refine (Real.rpow_le_rpow_of_exponent_le hX (by linarith : 3/2-w.re ≤ 1)).trans ?_
      rw [Real.rpow_one]
      exact le_mul_of_one_le_left hx.le hb) (fun _ => rfl)
  have h₃ := Pulse.reflect_mid (U:=U) (F:=part N d)
    (near_pulse N d (by norm_num : (0:ℝ) ≤ 1/2)).neg_time hX hδ hδ' hw hb (fun _ => rfl) h.unit k
  have h₄ := Pulse.reflect_left (F:=rest N d) (far_pulse N hd).neg_time hX hδ hδ' hw
    (fun _ => rfl) h.unit hB hu (show B * X ≤ B * X^δ * X by
      gcongr;exact le_mul_of_one_le_right (by linarith [hB.1]) hy)
  refine (four_way (h.formula X N (by linarith) hh ht)).trans
    ((add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)).trans_eq ?_)
  unfold price envelope
  ring
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Energy
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
abbrev Ticket := Σ q : ℕ, DirichletCharacter ℂ q
def tickets (Q : ℕ) : Finset Ticket := (Finset.Icc 1 Q).sigma
  (fun q => (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive))
def win (T : ℝ) := Set.Icc (-T) T
def energy (S : Finset ι) (T v : ℝ) (Φ : ι → ℝ → ℂ) :=
  ∑ i ∈ S, ∫ t in win T, ‖Φ i (t+v)‖^2
lemma ticket_iff {β : DirichletCharacter ℂ q} :
    (⟨q,β⟩:Ticket) ∈ tickets Q ↔ 1 ≤ q ∧ q ≤ Q ∧ β.IsPrimitive := by
  simp [tickets,and_assoc]
lemma energy_nn (S : Finset ι) (T v : ℝ) (Φ : ι → ℝ → ℂ) :
    0 ≤ energy S T v Φ :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
lemma Pulse.window (h : Pulse f) (T v : ℝ) :
    IntegrableOn (fun t => ‖f (t+v)‖^2) (win T) :=
  ((h.cont.comp (continuous_id.add continuous_const)).norm.pow 2).integrableOn_Icc
lemma energy_split (S : Finset ι) (T v : ℝ) {Ω : ι → ℝ → ℂ}
    (hΦ : ∀ i ∈ S, Pulse (Φ i)) (hΨ : ∀ i ∈ S, Pulse (Ψ i))
    (h : ∀ i ∈ S, ∀ x, Ω i x = Φ i x + Ψ i x) :
    energy S T v Ω ≤ 2*energy S T v Φ + 2*energy S T v Ψ := by
  simp only [energy,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add (((hΦ i hi).window T v).const_mul _) (((hΨ i hi).window T v).const_mul _)]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((((hΦ i hi).window T v).const_mul _).add (((hΨ i hi).window T v).const_mul _))
      (.of_forall fun t => ?_)
  dsimp only
  rw [h i hi]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖Φ i (t+v)‖-‖Ψ i (t+v)‖)]
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Sieve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
open Conjectures.NegMoments.BdhUncenteredVarianceClosure_aux (hybrid_large_sieve)
def poly (N : ℕ) (c : ℕ → ℂ) (i : Ticket) (t : ℝ) :=
  ∑ n ∈ Finset.Icc 1 N, c n * i.2 n * (n:ℂ)^(-(Complex.I*(t:ℂ)))
def near (N : ℕ) (c : ℕ → ℂ) (σ : ℝ) (i : Ticket) := nearSum N (tw i.2 c) σ
def far (N : ℕ) (c : ℕ → ℂ) (i : Ticket) := farSum N (tw i.2 c)
lemma unweighted (N Q : ℕ) (c : ℕ → ℂ) (hT : 0 < T) :
    energy (tickets Q) T 0 (poly N c) ≤
    π^3 * ((N:ℝ)+Q^2*T) * ∑ n ∈ Finset.Icc 1 N, ‖c n‖^2 := by
  refine le_trans ?_ (hybrid_large_sieve c N Q hT)
  rw [energy,tickets,Finset.sum_sigma]
  refine sum_le_sum fun q hq => ?_
  have ht : (q:ℝ)/q.totient ≥ 1 :=
    (one_le_div (by exact_mod_cast Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1 : (0:ℝ) < q.totient)).mpr
      (by exact_mod_cast Nat.totient_le q)
  have hs : -T ≤ T := by linarith
  simp only [intervalIntegral.integral_of_le hs,add_zero,win,integral_Icc_eq_integral_Ioc,poly]
  exact le_mul_of_one_le_left (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) ht
lemma translate_atom (c : ℕ → ℂ) (σ v t : ℝ) (i : Ticket) (hn : 0 < n) :
    LSeries.term (tw i.2 c) (line σ (t+v)) n =
    LSeries.term c (line σ v) n * i.2 n * (n:ℂ)^(-(Complex.I*(t:ℂ))) := by
  have he : line σ (t+v) = line σ v + Complex.I * (t:ℂ) := by
    unfold line;push_cast;ring
  rw [LSeries.term_of_ne_zero hn.ne',LSeries.term_of_ne_zero hn.ne',tw,he,
    cpow_add _ _ (by exact_mod_cast hn.ne'),cpow_neg]
  simp only [div_eq_mul_inv,mul_inv]
  ring
theorem sieve (N Q : ℕ) (c : ℕ → ℂ) (σ v : ℝ) (hT : 0 < T) :
    energy (tickets Q) T v (near N c σ) ≤
    π^3 * ((N:ℝ)+Q^2*T) * ∑ n ∈ Finset.Icc 1 N, (‖c n‖/(n:ℝ)^σ)^2 := by
  refine le_trans ?_ ((unweighted N Q (LSeries.term c (line σ v)) hT).trans ?_)
  · apply le_of_eq
    rw [energy,energy]
    refine sum_congr rfl fun i hi => integral_congr_ae (.of_forall fun t => ?_)
    simp only [near,nearSum,part,poly,add_zero]
    congr 2
    exact sum_congr rfl fun n hn => translate_atom c σ v t i (Finset.mem_Icc.mp hn).1
  · apply le_of_eq
    congr 1
    exact sum_congr rfl fun n hn => by
      rw [LSeries.norm_term_eq,ite_eq_right (show n ≠ 0 from (Nat.pos_of_ne_zero (by
        have := (Finset.mem_Icc.mp hn).1;omega)).ne'),line_re]
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Weights
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
variable {W : ℝ}
def wgt (δ : ℝ) (c : ℕ → ℂ) (n : ℕ) := ‖c n‖^2 / (n:ℝ)^(1+δ)
structure Budget (δ : ℝ) (c : ℕ → ℂ) (W : ℝ) : Prop where
  nonneg : 0 ≤ W
  cover : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, wgt δ c n ≤ W
theorem weight_exists (hc : Tiny c) (hδ : 0 < δ) : ∃ W, Budget δ c W := by
  have hv : Summable (Climb.weight δ c) := hc δ hδ
  exact ⟨_,Climb.mass_nn δ c,fun N => hv.sum_le_tsum _ (fun n _ => Climb.weight_nn δ c n)⟩
lemma near_weight (hσ : 1/2 ≤ σ) (hδ : 0 < δ) (hn : n ∈ Finset.Icc 1 N) :
    (‖c n‖/(n:ℝ)^σ)^2 ≤ (N:ℝ)^δ * wgt δ c n := by
  obtain ⟨hn,hN⟩ := Finset.mem_Icc.mp hn
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hy : 0 < (n:ℝ) := zero_lt_one.trans_le hx
  rw [div_pow,← Real.rpow_mul_natCast hy.le,wgt,Real.rpow_add hy,Real.rpow_one]
  have ht : (n:ℝ) ≤ (n:ℝ)^(σ*(↑(2:ℕ):ℝ)) := Real.self_le_rpow_of_one_le hx (by norm_num;linarith)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ ‖c n‖^2 * ((n:ℝ)^(σ*(↑(2:ℕ):ℝ))*(N:ℝ)^δ) := by gcongr
    _ = _ := by ring
lemma far_weight (hδ : δ ≤ 1/2) (hN : 1 ≤ N) (hn : N < n) :
    (‖c n‖/(n:ℝ)^(3/2:ℝ))^2 ≤ (N:ℝ)^(-2+δ) * wgt δ c n := by
  have hx : 0 < (N:ℝ) := by exact_mod_cast hN
  have hy : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx
    (by exact_mod_cast hn.le : (N:ℝ) ≤ n) (by linarith : -2+δ ≤ 0)) (by unfold wgt;positivity))
  rw [wgt,div_pow,← Real.rpow_mul_natCast hy.le,Nat.cast_ofNat,← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,← Real.rpow_add hy]
  norm_num
  ring_nf
  exact le_rfl
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Shell
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
variable {W : ℝ}
def after (N : ℕ) (c : ℕ → ℂ) (n : ℕ) := if N < n then c n else 0
lemma part_shell (h : N ≤ M) (c : ℕ → ℂ) (i : Ticket) (s : ℂ) :
    part N (tw i.2 c) s + part M (tw i.2 (after N c)) s = part M (tw i.2 c) s := by
  let V := Finset.Icc 1 M
  have he : Finset.Icc 1 N = V.filter (fun n => n ≤ N) := by
    ext n
    simp [V]
    omega
  unfold part
  rw [he,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hv : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1;omega
  by_cases ha : N < n
  · simp [ha,not_le.mpr ha,LSeries.term,tw,after]
  simp [ha,le_of_not_gt ha,LSeries.term,tw,after]
lemma far_split (h : N ≤ M) (c : ℕ → ℂ) (i : Ticket) (t : ℝ) :
    far N c i t = near M (after N c) (3/2) i t + far M c i t := by
  unfold far near farSum nearSum rest
  rw [← part_shell h c i]
  abel
lemma Budget.short (hw : Budget δ c W)
    (hδ : 0 < δ) (hσ : 1/2 ≤ σ) (hT : 0 < T) (hQ : (Q:ℝ)^2*T ≤ N) (v : ℝ) :
    energy (tickets Q) T v (near N c σ) ≤ 2*π^3*W*(N:ℝ)^(1+δ) := by
  have hn := hw.nonneg
  have hh : ∑ n ∈ Finset.Icc 1 N, (‖c n‖/(n:ℝ)^σ)^2 ≤ (N:ℝ)^δ*W := by
    refine (sum_le_sum (fun i hi => near_weight hσ hδ hi)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hw.cover N) (by positivity)
  refine (sieve _ _ _ _ _ hT).trans ((mul_le_mul (mul_le_mul_of_nonneg_left
    (by linarith : (N:ℝ)+Q^2*T ≤ N+N) (by positivity : 0 ≤ π^3)) hh
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
  rw [Real.rpow_add_of_nonneg (by positivity) (by positivity) (by positivity),Real.rpow_one]
  ring
lemma Budget.block (hw : Budget δ c W)
    (hδ : δ ≤ 1/2) (hN : 1 ≤ N) (hT : 0 < T) (hQ : (Q:ℝ)^2*T ≤ N) (v : ℝ) :
    energy (tickets Q) T v (near (16*N) (after N c) (3/2)) ≤
      17*π^3*W*(N:ℝ)^(-1+δ) := by
  have hn := hw.nonneg
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  have hh : ∑ n ∈ Finset.Icc 1 (16*N), (‖after N c n‖/(n:ℝ)^(3/2:ℝ))^2 ≤ (N:ℝ)^(-2+δ)*W := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw.cover (16*N)) (by positivity : 0 ≤ (N:ℝ)^(-2+δ)))
    rw [Finset.mul_sum]
    refine sum_le_sum fun n _ => ?_
    by_cases h : N < n
    · rw [after,ite_eq_left h]
      exact far_weight hδ hN h
    rw [after,ite_eq_right h,norm_zero,zero_div,zero_pow two_ne_zero,wgt]
    positivity
  have he : (↑(16*N:ℕ):ℝ)+Q^2*T ≤ 17*N := by push_cast;linarith
  refine (sieve _ _ _ _ _ hT).trans ((mul_le_mul (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ π^3)) hh (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)
  rw [show -1+δ=1+(-2+δ) by ring,Real.rpow_add hx 1,Real.rpow_one]
  ring
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Crude
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
variable {W : ℝ}
theorem tail_eq (N : ℕ) (hc : Tiny c) (hs : 1 < s.re) :
    rest N c s = ∑' n : ℕ, LSeries.term c s (n+(N+1)) := by
  have ht : Summable (LSeries.term c s) := hc.sum hs
  have he : Finset.range (N+1) = insert 0 (Finset.Icc 1 N) := by
    ext n;simp;omega
  have hh := ht.sum_add_tsum_nat_add (N+1)
  rw [he,sum_insert (by simp),LSeries.term_zero,zero_add] at hh
  rw [rest,LSeries,← hh,part,add_sub_cancel_left]
lemma tail_term_bound (hN : 1 ≤ N) (hn : N < n) (hδ : δ ≤ 1/2)
    (i : Ticket) (c : ℕ → ℂ) (t : ℝ) :
    ‖LSeries.term (tw i.2 c) (line (3/2) t) n‖ ≤
    (N:ℝ)^((-1+δ)/2) * ‖LSeries.term c (↑(1+δ/2:ℝ)) n‖ := by
  have hx : 0 < (N:ℝ) := by exact_mod_cast hN
  have hy : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hv : n ≠ 0 := by omega
  rw [LSeries.norm_term_eq,ite_eq_right hv,line_re,LSeries.norm_term_eq,ite_eq_right hv,ofReal_re,
    tw,norm_mul]
  have hm : (n:ℝ)^((-1+δ)/2) ≤ (N:ℝ)^((-1+δ)/2) :=
    Real.rpow_le_rpow_of_nonpos hx (by exact_mod_cast hn.le) (by linarith)
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (i.2.norm_le_one _))
    (by positivity)).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity)))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_right_comm,
    ← Real.rpow_add hy,show (-1+δ)/2+3/2=1+δ/2 by ring,mul_comm]
lemma far_bound (hc : Tiny c) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, 1 ≤ N → ∀ i : Ticket, ∀ t : ℝ,
      ‖far N c i t‖^2 ≤ D * (N:ℝ)^(-1+δ) := by
  let f := fun n => ‖LSeries.term c (↑(1+δ/2:ℝ)) n‖
  have hv : Summable f := (hc.sum (by simp;linarith : 1 < (↑(1+δ/2:ℝ):ℂ).re)).norm
  refine ⟨(∑' n, f n)^2,sq_nonneg _,fun N hN i t => ?_⟩
  have ht := ((summable_nat_add_iff (N+1)).mpr hv).mul_left ((N:ℝ)^((-1+δ)/2))
  have hh : ‖far N c i t‖ ≤ (N:ℝ)^((-1+δ)/2) * ∑' n, f n := by
    rw [far,farSum,tail_eq _ (hc.twist _) (by simp;norm_num)]
    refine (tsum_of_norm_bounded ht.hasSum (fun n => tail_term_bound hN (by omega) hδ' _ _ _)).trans ?_
    rw [tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh := hv.sum_add_tsum_nat_add (N+1)
    rw [← hh]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,div_mul_cancel₀ _ two_ne_zero,mul_comm]
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Contraction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
variable {W : ℝ}
lemma crude_energy (S : Finset Ticket) (hc : Tiny c) (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (T v : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → energy S T v (far N c) ≤ A * (N:ℝ)^(-1+δ) := by
  obtain ⟨D,hD,hd⟩ := far_bound hc hδ hδ'
  refine ⟨S.card * volume.real (win T) * D,by positivity,fun N hN => ?_⟩
  have hi : IntegrableOn (fun _ : ℝ => D*(N:ℝ)^(-1+δ)) (win T) volume :=
    integrableOn_const (by simp [win])
  refine (sum_le_sum (s:=S) (f:=fun i => ∫ t in win T, ‖far N c i (t+v)‖^2)
    (g:=fun _ => ∫ _t in win T, D*(N:ℝ)^(-1+δ)) (fun i _ =>
    integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi (.of_forall fun t =>
      hd N hN i (t+v)))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,setIntegral_const,smul_eq_mul]
  ring
lemma ratio_sixteen (hδ' : δ ≤ 1/2) (n : ℕ) :
    (↑(16*n:ℕ):ℝ)^(-1+δ) ≤ (1/4) * (n:ℝ)^(-1+δ) := by
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16)
    (by linarith : -1+δ ≤ -(1/2))).trans_eq ?_
  rw [Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow]
  norm_num
theorem tail_iteration (hδ' : δ ≤ 1/2) (hB : 0 ≤ B) (E : ℕ → ℝ)
    (hu : ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → E n ≤ A*(n:ℝ)^(-1+δ))
    (h : ∀ n : ℕ, 1 ≤ n → X ≤ n →
      E n ≤ B*(n:ℝ)^(-1+δ) + 2*E (16*n)) (hN : 1 ≤ N) (hX : X ≤ N) :
    E N ≤ 2*B*(N:ℝ)^(-1+δ) := by
  obtain ⟨A,hA,ha⟩ := hu
  have hv (j : ℕ) : ∀ n : ℕ, 1 ≤ n → X ≤ n →
      E n ≤ (2*B+A*(1/2)^j)*(n:ℝ)^(-1+δ) := by
    induction j with
    | zero =>
      intro n hn _
      exact (ha n hn).trans (mul_le_mul_of_nonneg_right (by simp [hB]) (by positivity))
    | succ j ih =>
      intro n hn hx
      have ht := ih (16*n) (by omega) (hx.trans (by exact_mod_cast (show n ≤ 16*n by omega)))
      refine (h n hn hx).trans ?_
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ht.trans
        (mul_le_mul_of_nonneg_left (ratio_sixteen hδ' n) (by positivity))) (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
      rw [pow_succ]
      ring
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hh := ((ht.const_mul A).const_add (2*B)).mul_const ((N:ℝ)^(-1+δ))
  simpa using ge_of_tendsto' hh (fun j => hv j N hN hX)
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Tail
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
variable {W : ℝ}
lemma near_pulses (N : ℕ) (c : ℕ → ℂ) (hσ : 0 ≤ σ) (i : Ticket) :
    Pulse (near N c σ i) := near_pulse N _ hσ
lemma far_pulses (N : ℕ) (hc : Tiny c) (i : Ticket) :
    Pulse (far N c i) := far_pulse N (hc.twist _)
lemma Budget.tail (hw : Budget δ c W) (hc : Tiny c)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hN : 1 ≤ N) (hT : 0 < T)
    (hQ : (Q:ℝ)^2*T ≤ N) (v : ℝ) :
    energy (tickets Q) T v (far N c) ≤ 2*(34*π^3*W)*(N:ℝ)^(-1+δ) := by
  have hn := hw.nonneg
  refine tail_iteration hδ' (by positivity) (fun n => energy (tickets Q) T v (far n c))
    (crude_energy _ hc hδ hδ' T v) ?_ hN hQ
  intro n h1 hx
  refine (energy_split _ T v (fun i _ => near_pulses (16*n) (after n c) (by norm_num) i)
    (fun i _ => far_pulses (16*n) hc i) (Ω:=far n c)
    (fun i _ => far_split (by omega) c i)).trans ?_
  exact add_le_add ((mul_le_mul_of_nonneg_left (hw.block hδ' h1 hT hx v)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)) le_rfl
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Integration
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
variable {W : ℝ}
lemma Pulse.product (hf : Pulse f) (T : ℝ) :
    Integrable (fun p : ℝ × ℝ => majorant 4 p.2 * ‖f (p.1+p.2)‖^2)
      ((volume.restrict (win T)).prod volume) := by
  obtain ⟨C,hC,hc⟩ := hf.bd
  have hi : IntegrableOn (fun _ : ℝ => C^2) (win T) := integrableOn_const (by simp [win])
  have he : Continuous (fun p : ℝ × ℝ => majorant 4 p.2 * ‖f (p.1+p.2)‖^2) := by
    have := hf.cont
    have := gauss_cont
    unfold majorant
    fun_prop
  refine (Integrable.mul_prod hi (majorant_int 4)).mono' he.aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (majorant_nonneg _ _) (sq_nonneg _)),mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc _) _) (majorant_nonneg _ _)
lemma Pulse.blur_int (hf : Pulse f) (T : ℝ) : IntegrableOn (blur f) (win T) :=
  (hf.product T).integral_prod_left
lemma Pulse.blur_swap (hf : Pulse f) (T : ℝ) :
    (∫ t in win T, blur f t) =
      ∫ v : ℝ, majorant 4 v * ∫ t in win T, ‖f (t+v)‖^2 := by
  unfold blur
  rw [integral_integral_swap (f:=fun t v => majorant 4 v * ‖f (t+v)‖^2) (hf.product T)]
  simp_rw [integral_const_mul]
lemma Pulse.blur_right (hf : Pulse f) (T : ℝ) :
    Integrable (fun v => majorant 4 v * ∫ t in win T, ‖f (t+v)‖^2) := by
  simpa only [integral_const_mul] using (hf.product T).integral_prod_right
theorem sum_blur (h : ∀ i ∈ S, Pulse (Φ i)) (hA : 0 ≤ A)
    (he : ∀ v, energy S T v Φ ≤ A) :
    ∑ i ∈ S, (∫ t in win T, blur (Φ i) t) ≤ budget * A := by
  have h₁ := integral_finsetSum S (fun i hi => (h i hi).blur_right T)
  simp_rw [← Finset.mul_sum] at h₁
  simp only [sum_congr rfl (fun i hi => (h i hi).blur_swap T),← h₁]
  refine (integral_mono_of_nonneg (.of_forall fun v =>
    mul_nonneg (majorant_nonneg _ v) (energy_nn S T v Φ))
    ((majorant_int 4).mul_const A) (.of_forall fun v =>
      mul_le_mul_of_nonneg_left (he v) (majorant_nonneg _ v))).trans ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le) hA
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Reversal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
variable {W : ℝ}
def flipChar (i : Ticket) : Ticket := ⟨i.1,i.2⁻¹⟩
lemma flip_flip (i : Ticket) : flipChar (flipChar i) = i := by
  obtain ⟨q,χ⟩ := i
  change (⟨q,χ⁻¹⁻¹⟩ : Ticket) = ⟨q,χ⟩
  rw [inv_inv]
lemma flip_mem {i : Ticket} (hi : i ∈ tickets Q) : flipChar i ∈ tickets Q := by
  obtain ⟨q,χ⟩ := i
  rw [ticket_iff] at hi
  exact ticket_iff.mpr ⟨hi.1,hi.2.1,hi.2.2.inv⟩
lemma flip_sum (Q : ℕ) (G : Ticket → ℝ) :
    ∑ i ∈ tickets Q, G (flipChar i) = ∑ i ∈ tickets Q, G i := by
  apply sum_bij' (fun i _ => flipChar i) (fun i _ => flipChar i)
  · exact fun _ hi => flip_mem hi
  · exact fun _ hi => flip_mem hi
  · exact fun i _ => flip_flip i
  · exact fun i _ => flip_flip i
  · exact fun i _ => rfl
lemma win_flip (hT : 0 ≤ T) (G : ℝ → ℝ) :
    (∫ t in win T, G (-t)) = ∫ t in win T, G t := by
  simp only [win,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self hT)]
  rw [intervalIntegral.integral_comp_neg,neg_neg]
def reverseFamily (Φ : Ticket → ℝ → ℂ) (i : Ticket) := revertTime (Φ (flipChar i))
lemma energy_rev (Q : ℕ) (hT : 0 ≤ T) (v : ℝ) (Φ : Ticket → ℝ → ℂ) :
    energy (tickets Q) T v (reverseFamily Φ) = energy (tickets Q) T (-v) Φ := by
  rw [energy,energy,← flip_sum Q (fun i => ∫ t in win T, ‖Φ i (t + -v)‖^2)]
  refine sum_congr rfl fun i _ => ?_
  rw [← win_flip hT (fun t => ‖Φ (flipChar i) (t + -v)‖^2)]
  simp only [reverseFamily,revertTime,neg_add]
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Bundle
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
variable {W : ℝ}
def bundle (X : ℝ) (f g : ℝ → ℂ) (t : ℝ) :=
  blur f t + X^2 * blur g t
lemma bundle_int (hf : Pulse f) (hg : Pulse g) (X T : ℝ) :
    IntegrableOn (bundle X f g) (win T) :=
  (hf.blur_int T).add ((hg.blur_int T).const_mul _)
lemma sum_bundle (hΦ : ∀ i ∈ S, Pulse (Φ i)) (hΨ : ∀ i ∈ S, Pulse (Ψ i))
    (hW : 0 ≤ W) (hN : 1 ≤ N)
    (h₁ : ∀ v, energy S T v Φ ≤ 2*π^3*W*(N:ℝ)^(1+δ))
    (h₂ : ∀ v, energy S T v Ψ ≤ 2*(34*π^3*W)*(N:ℝ)^(-1+δ)) :
    ∑ i ∈ S, (∫ t in win T, bundle N (Φ i) (Ψ i) t) ≤
      70*budget*π^3*W*(N:ℝ)^(1+δ) := by
  have he (i) (hi : i ∈ S) :
      (∫ t in win T, bundle N (Φ i) (Ψ i) t) =
      (∫ t in win T, blur (Φ i) t) + (N:ℝ)^2 * (∫ t in win T, blur (Ψ i) t) := by
    unfold bundle
    rw [integral_add ((hΦ i hi).blur_int T)
      (((hΨ i hi).blur_int T).const_mul _),integral_const_mul]
  rw [sum_congr rfl he,Finset.sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (sum_blur hΦ (by positivity) h₁)
    (mul_le_mul_of_nonneg_left (sum_blur hΨ (by positivity) h₂) (sq_nonneg _))).trans_eq ?_
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  have hh : (N:ℝ)^2 * (N:ℝ)^(-1+δ) = (N:ℝ)^(1+δ) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hx]
    norm_num
    ring_nf
  linear_combination 68*budget*π^3*W*hh
end GLPrime.Eisen.Hybrid
end
end

-- Hybrid.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Hybrid
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Complex Set MeasureTheory
open scoped Interval
variable {F G : ℂ → ℂ} {A B C D R T X Y u₀ v₀ r t δ ε σ : ℝ}
open GLPrime.Smooth.Edge
open General
open Rankin (argR)
variable {U M : ℕ} {c d : ℕ → ℂ} {ω : ℂ}
variable {f g : ℝ → ℂ}
open Rankin (tw)
variable {ι : Type} {S : Finset ι} {Φ Ψ : ι → ℝ → ℂ} {v : ℝ}
variable {W : ℝ}
def cover (δ : ℝ) (N : ℕ) (c d : ℕ → ℂ) (i : Ticket) :=
  envelope δ N N (tw i.2 c) (tw i.2⁻¹ d)
lemma cover_def (δ : ℝ) (N : ℕ) (c d : ℕ → ℂ) (i : Ticket) (t : ℝ) :
    cover δ N c d i t =
      bundle N (near N c (shortTime δ) i) (far N c i) t +
      bundle N (reverseFamily (near N d (1/2)) i) (reverseFamily (far N d) i) t := rfl
lemma cover_nn (δ : ℝ) (N : ℕ) (c d : ℕ → ℂ) (i : Ticket) (t : ℝ) :
    0 ≤ cover δ N c d i t := by
  have hb (f g : ℝ → ℂ) : 0 ≤ bundle N f g t := add_nonneg (blur_nn _ _) (mul_nonneg (sq_nonneg _) (blur_nn _ _))
  rw [cover_def]
  exact add_nonneg (hb _ _) (hb _ _)
lemma cover_int (hc : Tiny c) (hd : Tiny d) (hδ : 0 < δ) (N : ℕ) (i : Ticket) (T : ℝ) :
    IntegrableOn (cover δ N c d i) (win T) :=
  (bundle_int (near_pulses N c (by unfold shortTime;linarith : 0 ≤ shortTime δ) i)
    (far_pulses N hc i) N T).add
  (bundle_int (near_pulses N d (by norm_num : (0:ℝ) ≤ 1/2) (flipChar i)).neg_time
    (far_pulses N hd (flipChar i)).neg_time N T)
lemma sum_cover {V : ℝ} (hw : Budget δ c W) (hv : Budget δ d V)
    (hc : Tiny c) (hd : Tiny d) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hN : 1 ≤ N) (hT : 0 < T) (hQ : (Q:ℝ)^2*T ≤ N) :
    ∑ i ∈ tickets Q, (∫ t in win T, cover δ N c d i t) ≤
      70*budget*π^3*(W+V)*(N:ℝ)^(1+δ) := by
  have ha : 1/2 ≤ shortTime δ := by unfold shortTime;linarith
  have hb : (0:ℝ) ≤ 1/2 := by norm_num
  have hl (i : Ticket) := bundle_int (near_pulses N c (hb.trans ha) i) (far_pulses N hc i) (N:ℝ) T
  have hr (i : Ticket) := bundle_int (near_pulses N d hb (flipChar i)).neg_time
    (far_pulses N hd (flipChar i)).neg_time (N:ℝ) T
  have h₁ := sum_bundle (fun i _ => near_pulses N c (hb.trans ha) i)
    (fun i _ => far_pulses N hc i) hw.nonneg hN (hw.short hδ ha hT hQ) (hw.tail hc hδ hδ' hN hT hQ)
  have h₂ := sum_bundle (Φ:=reverseFamily (near N d (1/2))) (Ψ:=reverseFamily (far N d))
    (S:=tickets Q) (T:=T) (fun i _ => (near_pulses N d hb (flipChar i)).neg_time)
    (fun i _ => (far_pulses N hd (flipChar i)).neg_time) hv.nonneg hN
    (fun v => by rw [energy_rev Q hT.le];exact hv.short hδ le_rfl hT hQ _)
    (fun v => by rw [energy_rev Q hT.le];exact hv.tail hd hδ hδ' hN hT hQ _)
  simp_rw [cover_def,reverseFamily]
  rw [sum_congr rfl (fun i _ => integral_add (hl i) (hr i)),Finset.sum_add_distrib]
  exact (add_le_add h₁ h₂).trans_eq (by ring)
end GLPrime.Eisen.Hybrid
end
end

-- Lindelof.Annulus
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Line.Series
open Real (log exp)
open Metric Set
variable {X Y x y t σ η δ ρ u v h M A B C D H T R r d a b ε : ℝ} {p q N m n j : ℕ}
  {F G : ℂ → ℂ} {z s w : ℂ} {ψ : DirichletCharacter ℂ q}
lemma annulus_max (hr : 0 < r) (hR : r < R)
    (hF : ∀ w, r ≤ ‖w‖ → ‖w‖ ≤ R → DifferentiableAt ℂ F w)
    (h₁ : ∀ w, ‖w‖ = r → ‖F w‖ ≤ A) (h₂ : ∀ w, ‖w‖ = R → ‖F w‖ ≤ A)
    (hz : r ≤ ‖z‖) (hz' : ‖z‖ ≤ R) : ‖F z‖ ≤ A := by
  let V := {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ R}
  have hc : IsClosed V := (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
  have hb : Bornology.IsBounded V :=
    (isBounded_closedBall (x:=(0:ℂ)) (r:=R)).subset (fun _ hw => mem_closedBall_zero_iff.mpr hw.2)
  have hd : DifferentiableOn ℂ F V :=
    fun w hw => (hF w hw.1 hw.2).differentiableWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hb
    ⟨hd,by rw [hc.closure_eq];exact hd.continuousOn⟩ ?_ (subset_closure (show z ∈ V from ⟨hz,hz'⟩))
  intro w hw
  have hh := hc.frontier_subset hw
  rcases hh.1.eq_or_lt with he|h₀
  · exact h₁ w he.symm
  rcases hh.2.eq_or_lt with he|h₃
  · exact h₂ w he
  apply False.elim
  apply hw.2
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset ((continuous_norm.continuousAt.eventually (lt_mem_nhds h₀)).and
    (continuous_norm.continuousAt.eventually (gt_mem_nhds h₃))) fun v hv => ⟨hv.1.le,hv.2.le⟩
theorem log_interpolate (hr : 0 < r) (h₁ : r < a) (h₂ : a < R)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ w, ‖w‖ ≤ R → DifferentiableAt ℂ F w)
    (hu : ∀ w, ‖w‖ ≤ r → ‖F w‖ ≤ A) (hv : ∀ w, ‖w‖ ≤ R → ‖F w‖ ≤ B)
    (n : ℕ) (hz : ‖z‖ ≤ a) : ‖F z‖ ≤ A*(a/r)^n + B*(a/R)^n := by
  have ha := hr.trans h₁
  have hR := ha.trans h₂
  by_cases hx : ‖z‖ ≤ r
  · exact (hu z hx).trans ((le_mul_of_one_le_right hA
      (one_le_pow₀ ((one_le_div hr).mpr h₁.le))).trans (le_add_of_nonneg_right (by positivity)))
  have hl : r < ‖z‖ := lt_of_not_ge hx
  let H := fun w : ℂ => F w / w^n
  have hd (w : ℂ) (hw : r ≤ ‖w‖) (hw' : ‖w‖ ≤ R) : DifferentiableAt ℂ H w :=
    (hF w hw').div (differentiableAt_id.pow n)
      (pow_ne_zero _ (norm_pos_iff.mp (hr.trans_le hw)))
  have hm : ‖H z‖ ≤ A/r^n + B/R^n := by
    refine annulus_max hr (h₁.trans h₂) hd ?_ ?_ hl.le (hz.trans h₂.le)
    · intro w hw
      unfold H
      rw [norm_div,norm_pow,hw]
      exact (div_le_div_of_nonneg_right (hu w hw.le) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · intro w hw
      unfold H
      rw [norm_div,norm_pow,hw]
      exact (div_le_div_of_nonneg_right (hv w hw.le) (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
  unfold H at hm
  rw [norm_div,norm_pow] at hm
  refine ((div_le_iff₀ (pow_pos (hr.trans hl) n)).mp hm).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n)
      (by positivity : 0 ≤ A/r^n + B/R^n)).trans_eq ?_)
  rw [div_pow,div_pow]
  ring
end GLPrime.Line.Series
end
end

-- Lindelof.TwoRadii
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Line.Series
open Real (log exp)
open Metric Set
variable {X Y x y t σ η δ ρ u v h M A B C D H T R r d a b ε : ℝ} {p q N m n j : ℕ}
  {F G : ℂ → ℂ} {z s w : ℂ} {ψ : DirichletCharacter ℂ q}
lemma log_bound_circle {J : ℂ → ℂ} (hR : 0 < R) (hr : 0 < r) (hr' : r < R)
    (hJ : J 0 = 0)
    (h₁ : ∀ z ∈ ball (0:ℂ) R, DifferentiableAt ℂ J z)
    (h₂ : ∀ z ∈ ball (0:ℂ) R, (J z).re = log ‖F z‖ - log ‖F 0‖)
    (h₀ : ∀ z ∈ ball (0:ℂ) R, F z ≠ 0)
    (hB : 0 < B)
    (hb : ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ exp B * ‖F 0‖)
    (z : ℂ) (hz : ‖z‖ ≤ r) : ‖J z‖ ≤ 2*r*B / (R-r) := by
  have hs := mem_ball_zero_iff.mpr (hz.trans_lt hr')
  have h₃ : DifferentiableOn ℂ J (ball 0 R) :=
    fun w hw => (h₁ w hw).differentiableWithinAt
  have hx := norm_pos_iff.mpr (h₀ _ (mem_ball_self hR))
  have hv : Set.MapsTo J (ball 0 R) {w | w.re ≤ B} := by
    intro w hw
    change (J w).re ≤ B
    have he := Real.log_le_log (norm_pos_iff.mpr (h₀ w hw)) (hb w hw)
    rw [Real.log_mul (Real.exp_pos _).ne' hx.ne',Real.log_exp] at he
    rw [h₂ w hw]
    linarith
  have hu := Complex.borelCaratheodory_zero hB h₃ hv hR hs hJ
  refine hu.trans ?_
  apply div_le_div₀ _ _ (by positivity) (by linarith) <;> first | positivity | nlinarith | gcongr
def DiskBounds (F : ℂ → ℂ) (T : ℝ) :=
  AnalyticOnNhd ℂ F (ball 0 (3/2)) ∧
    (∀ z ∈ ball (0:ℂ) (3/2), F z ≠ 0) ∧
    (∀ z ∈ ball (0:ℂ) (3/2), ‖F z‖ ≤ exp (903*T) * ‖F 0‖) ∧
    (∀ z ∈ ball (0:ℂ) (1/2), ‖F z‖ ≤ exp 32 * ‖F 0‖)
theorem small_inverse_disk (ha : 1 ≤ a) (ha' : a < 3/2) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : ℂ → ℂ) (T : ℝ), 0 < T → DiskBounds F T →
      ∀ z : ℂ, ‖z‖ ≤ a → ‖F 0‖ ≤ exp (C+ε*T)*‖F z‖ := by
  obtain ⟨R,haR,hR⟩ := exists_between ha'
  have hR₀ : 0 < R := by linarith
  let B := 2*R*903 / (3/2-R)
  have hB : 0 < B := div_pos (by positivity) (by linarith)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ a/R by
    exact div_nonneg (by linarith) hR₀.le) ((div_lt_one hR₀).mpr haR)
  obtain ⟨n,hn⟩ := ((hpow.const_mul B).eventually
    (gt_mem_nhds (show B*0 < ε by simpa using he))).exists
  let A : ℝ := 2*(1/4)*32 / (1/2-1/4)
  have hA : 0 < A := by norm_num [A]
  have ha₀ : 0 < a := by linarith
  refine ⟨A*(a/(1/4))^n,by positivity,fun F T hT ⟨hf,h₀,hb,hc⟩ z hz => ?_⟩
  have h₃ : 0 < (3:ℝ)/2 := by norm_num
  obtain ⟨J,hJ,h₁,h₂⟩ := normalized_log h₃ hf h₀
  have hd (w : ℂ) (hw : w ∈ ball (0:ℂ) (3/2)) := (h₁ w hw).differentiableAt
  have hv (w : ℂ) (hw : ‖w‖ ≤ R) : ‖J w‖ ≤ B*T := by
    convert log_bound_circle h₃ hR₀ hR hJ hd h₂ h₀ (by positivity) hb w hw using 1
    unfold B
    ring
  have hx : ball (0:ℂ) (1/2) ⊆ ball 0 (3/2) := ball_subset_ball (by norm_num)
  have hu (w : ℂ) (hw : ‖w‖ ≤ 1/4) : ‖J w‖ ≤ A :=
    log_bound_circle (by norm_num) (by norm_num) (by norm_num) hJ
      (fun v h => hd v (hx h)) (fun v h => h₂ v (hx h)) (fun v h => h₀ v (hx h))
      (by norm_num) hc w hw
  have hj := log_interpolate (by norm_num) (by linarith : (1:ℝ)/4 < a)
    haR hA.le (mul_pos hB hT).le (fun w hw => hd w (mem_ball_zero_iff.mpr (hw.trans_lt hR)))
    hu hv n hz
  have hs := mem_ball_zero_iff.mpr (hz.trans_lt ha')
  have hy := (abs_le.mp ((Complex.abs_re_le_norm _).trans hj)).1
  rw [h₂ _ hs] at hy
  have hh := norm_pos_iff.mpr (h₀ z hs)
  refine (Real.log_le_log_iff (norm_pos_iff.mpr (h₀ 0 (mem_ball_self h₃)))
    (mul_pos (Real.exp_pos _) hh)).mp ?_
  rw [Real.log_mul (Real.exp_pos _).ne' hh.ne',Real.log_exp]
  change B*(a/R)^n < ε at hn
  linarith [mul_lt_mul_of_pos_right hn hT]
end GLPrime.Line.Series
end
end

end Ogp01AnglesTypicalProof
