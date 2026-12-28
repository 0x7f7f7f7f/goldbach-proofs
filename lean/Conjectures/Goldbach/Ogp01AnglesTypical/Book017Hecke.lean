import Conjectures.Goldbach.Ogp01AnglesTypical.Book003Local
import Conjectures.Goldbach.Ogp01AnglesTypical.Book005AngleLaw
import Conjectures.Goldbach.Ogp01AnglesTypical.Book008PrimeMass
import Conjectures.Goldbach.Ogp01AnglesTypical.Book009Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book011Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book016Orbit
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Hecke.Preserve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
lemma branch_bound [NeZero p] (hm : Moderate k C (series c)) (χ : DirichletCharacter ℂ M)
    (x : Option (ZMod p)) :
    ∃ B : ℝ, ∀ z : ℂ, 0 < z.im → ‖branch p k χ (series c) z x‖ * z.im ^ ((k:ℝ)/2) ≤ B := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  cases x with
  | none =>
    refine ⟨‖χ p * (p:ℂ)^k‖ * (C/(p:ℝ)^((k:ℝ)/2)),fun z hz => ?_⟩
    rw [branch,norm_mul,mul_assoc]
    simpa only [Complex.ofReal_natCast] using mul_le_mul_of_nonneg_left
      ((hm.dilate hp).growth z hz) (norm_nonneg (χ p * (p:ℂ)^k))
  | some i =>
    refine ⟨C/((p:ℝ)⁻¹)^((k:ℝ)/2),fun z hz => ?_⟩
    have ht := (hm.dilate (inv_pos.mpr hp)).growth ((i.val:ℂ)+z)
      (by simpa only [Complex.add_im,Complex.natCast_im,zero_add] using hz)
    rw [Complex.ofReal_inv,Complex.ofReal_natCast,mul_comm (p:ℂ)⁻¹,← div_eq_mul_inv,
      Complex.add_im,Complex.natCast_im,zero_add] at ht
    exact ht
lemma growth [NeZero p] (hc : Fourier c) (hm : Moderate k C (series c))
    (hk : 0 < k) (χ : DirichletCharacter ℂ M) :
    ∃ B : ℝ, ∀ z : ℂ, 0 < z.im → ‖series (apply k p χ c) z‖ * z.im ^ ((k:ℝ)/2) ≤ B := by
  choose B hB using branch_bound (p:=p) hm χ
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  refine ⟨(∑ i, B i)/p,fun z hz => ?_⟩
  rw [le_div_iff₀' hp,← mul_assoc,← Complex.norm_natCast,← norm_mul,formula hc hk χ hz]
  exact (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
    (by rw [sum_mul];exact sum_le_sum fun i _ => hB i _ hz)
lemma preserve [NeZero M] (hc : c ∈ nebSpace k χ) (hk : 0 < k)
    (hp : p.Prime) (h : p.Coprime M) : apply k p χ c ∈ nebSpace k χ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨B,hB⟩ := principal_moderate hc.1.1
  obtain ⟨_,hb⟩ := growth (p:=p) hc.1.1.1 hB hk χ
  exact neb_of (fourier hc.1.1.1 _ _) hk hb (support hc h) (rule hc hk hp h)
end GLPrime.Registry.Operators
end
end

-- Hecke.Commutation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
lemma stretch_mul (p q : ℕ) (c : ℕ → ℂ) :
    DM.stretch p (DM.stretch q c) = DM.stretch (p*q) c := by
  funext n
  by_cases hp : p ∣ n
  · simp only [DM.stretch,ite_eq_left hp,Nat.dvd_div_iff_mul_dvd hp,Nat.div_div_eq_div_mul]
  have hh : ¬ p*q ∣ n := fun hd => hp ((dvd_mul_right _ _).trans hd)
  simp [DM.stretch,hp,hh]
lemma thin_stretch (h : p.Coprime q) (c : ℕ → ℂ) :
    thin p (DM.stretch q c) = DM.stretch q (thin p c) := by
  funext n
  simp only [thin,DM.stretch,h.symm.dvd_mul_left]
  split
  · rename_i hd
    rw [Nat.mul_div_assoc p hd]
  rfl
lemma expand (p q k : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) :
    apply k p χ (apply k q χ c) =
      (thin (q*p) c + (χ q*(q:ℂ)^(k-1)) • thin p (DM.stretch q c)) +
      (χ p*(p:ℂ)^(k-1)) • (DM.stretch p (thin q c) +
        (χ q*(q:ℂ)^(k-1)) • DM.stretch (p*q) c) := by
  rw [← stretch_mul]
  funext n
  simp only [apply,thin,Pi.add_apply,Pi.smul_apply,smul_eq_mul,DM.stretch,mul_assoc]
  split_ifs <;> simp
lemma commute_apply (hp : p.Prime) (hq : q.Prime) (k : ℕ) (χ : DirichletCharacter ℂ M)
    (c : ℕ → ℂ) : apply k p χ (apply k q χ c) = apply k q χ (apply k p χ c) := by
  by_cases he : p = q
  · rw [he]
  have h := (Nat.coprime_primes hp hq).mpr he
  rw [expand,expand,thin_stretch h,thin_stretch h.symm,Nat.mul_comm q p,smul_add,smul_add,
    smul_comm (χ p * (p:ℂ)^(k-1)) (χ q * (q:ℂ)^(k-1))]
  abel
abbrev Good (M : ℕ) := {p : ℕ // p.Prime ∧ p.Coprime M}
variable [NeZero M]
def action (hk : 0 < k) (χ : DirichletCharacter ℂ M) (p : Good M) :
    Module.End ℂ (nebSpace k χ) where
  toFun c := ⟨_,preserve c.property hk p.property.1 p.property.2⟩
  map_add' c d := by
    apply Subtype.ext
    funext n
    change apply k p.val χ (c.val+d.val) n = apply k p.val χ c.val n + apply k p.val χ d.val n
    simp only [at_n,Pi.add_apply]
    split <;> ring
  map_smul' z c := by
    apply Subtype.ext
    funext n
    change apply k p.val χ (z • c.val) n = z • apply k p.val χ c.val n
    simp only [at_n,Pi.smul_apply,smul_eq_mul]
    split <;> ring
lemma commuting (hk : 0 < k) (χ : DirichletCharacter ℂ M) (p q : Good M) :
    Commute (action hk χ p) (action hk χ q) :=
  LinearMap.ext fun c => Subtype.ext (commute_apply p.property.1 q.property.1 k χ c.val)
end GLPrime.Registry.Operators
end
end

-- Hecke.Simultaneous
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {ι V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {T : ι → Module.End ℂ V}
def Invariant (T : ι → Module.End ℂ V) (S : Submodule ℂ V) :=
  ∀ i, ∀ x ∈ S, T i x ∈ S
omit [FiniteDimensional ℂ V] in
lemma eigenspace_invariant (hc : ∀ i j, Commute (T i) (T j)) (i : ι) (a : ℂ) :
    Invariant T ((T i).eigenspace a) := by
  intro j x hx
  have hh := DFunLike.congr_fun (hc i j).eq x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,Module.End.mem_eigenspace_iff.mp hx,map_smul] at hh
  exact Module.End.mem_eigenspace_iff.mpr hh
theorem simultaneous (hc : ∀ i j, Commute (T i) (T j)) {W : Submodule ℂ V}
    (hw : Invariant T W) (hne : W ≠ ⊥) :
    ∃ x ∈ W, x ≠ (0:V) ∧ ∀ i, ∃ a : ℂ, T i x = a • x := by
  let family := {S : Submodule ℂ V | S ≤ W ∧ Invariant T S ∧ S ≠ ⊥}
  obtain ⟨S,⟨hS,hs,hn⟩,hm⟩ := wellFounded_lt.has_min family ⟨W,le_rfl,hw,hne⟩
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨x,hx,hx'⟩ := S.ne_bot_iff.mp hn
  refine ⟨x,hS hx,hx',fun i => ?_⟩
  let U : Module.End ℂ S := (T i).restrict (hs i)
  obtain ⟨a,ha⟩ := U.exists_eigenvalue
  obtain ⟨y,hy⟩ := ha.exists_hasEigenvector
  have hv : S ⊓ (T i).eigenspace a ∈ family := by
    refine ⟨inf_le_left.trans hS,fun j z hz =>
      ⟨hs j z hz.1,eigenspace_invariant hc i a j z hz.2⟩,?_⟩
    exact (Submodule.ne_bot_iff _).mpr ⟨y.val,⟨y.property,Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val hy.apply_eq_smul)⟩,fun hh => hy.2 (Subtype.ext hh)⟩
  have hh : S ≤ (T i).eigenspace a := by
    by_contra h
    exact hm _ hv (inf_lt_left.mpr h)
  exact ⟨a,Module.End.mem_eigenspace_iff.mp (hh hx)⟩
end GLPrime.Registry.Operators
end
end

-- Hecke.Eigen
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
def up (χ : DirichletCharacter ℂ M) : DirichletCharacter ℂ (M^2) :=
  χ.changeLevel (dvd_pow_self _ (by decide))
lemma up_nat (χ : DirichletCharacter ℂ M) (n : ℕ) : up χ n = χ n := by
  by_cases hc : n.Coprime M
  · simpa [up] using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ
      (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) (hc.pow_right 2).isCoprime
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp
      (show ¬ n.Coprime (M^2) by simp [Nat.coprime_pow_right_iff,hc])),
    MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hc)]
lemma up_int (χ : DirichletCharacter ℂ M) {u v a b : ℤ}
    (he : a*v-b*u = 1) (hu : ((M^2:ℕ):ℤ) ∣ u) : up χ v = χ (v:ZMod M) :=
  DirichletCharacter.changeLevel_eq_cast_of_dvd' χ _
    ((coprime_lower he).of_isCoprime_of_dvd_right hu)
structure Eigen (k : ℕ) (χ : DirichletCharacter ℂ M) (c : ℕ → ℂ) : Prop where
  mem : c ∈ nebSpace k χ
  one : c 1 = 1
  eigen : ∀ p : ℕ, p.Prime → p.Coprime M → apply k p χ c = c p • c
lemma Eigen.euler (hc : Eigen k χ c) : EulerLaw (up χ) (k-1) c := by
  refine ⟨hc.one,fun p hp n => ?_⟩
  rw [up_nat]
  by_cases h : p.Coprime M
  · rw [eq_sub_iff_add_eq,← at_n]
    exact congrFun (hc.eigen p hp h) n
  rw [hc.mem.1.2 p h,hc.mem.1.2 _ (fun hn => h (Nat.coprime_mul_iff_left.mp hn).1),
    MulChar.map_nonunit χ (mt (ZMod.isUnit_iff_coprime _ _).mp h)]
  simp
theorem Eigen.form (hc : Eigen k χ c) (hk : 2 ≤ k) :
    OGP.Form (M^2) k (up χ) c := by
  refine ⟨pow_pos (NeZero.pos M) _,hk,principal_zero hc.mem.1.1,hc.one,hc.mem.1.1.1,
    hc.mem.1.1.2.global,fun a b u v he hu z hz => ?_,hc.euler.hecke⟩
  rw [up_int χ he hu]
  exact neb_rule hc.mem _ _ _ _ he hu _ hz
lemma eigen_of_form (f : OGP.Form (M^2) k (up χ) c)
    (hu : ∀ n : ℕ, ¬ n.Coprime M → c n = 0) : Eigen k χ c := by
  obtain ⟨_,_,hb⟩ := f.bound
  refine ⟨neb_of f.summ (by have := f.weight;omega) hb hu ?_,f.one,?_⟩
  · intro a b u v he ht z hz
    rw [f.modular _ _ _ _ he ht z hz,up_int χ he ht]
    rfl
  intro p hp _
  funext n
  have ht := at_all f hp n
  rw [up_nat] at ht
  exact ht.symm
end GLPrime.Registry.Operators
end
end

-- Hecke.Normalize
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
lemma first_coeff (hc : c ∈ nebSpace k χ)
    (ho : ∀ p : ℕ, p.Prime → p.Coprime M → ∃ z : ℂ, apply k p χ c = z • c)
    (h0 : c 1 = 0) : c = 0 := by
  funext n
  change c n = 0
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz];exact principal_zero hc.1.1
    by_cases hn : n = 1
    · rwa [hn]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨m,rfl⟩ := hd
    by_cases ht : p.Coprime M
    · obtain ⟨z,hz'⟩ := ho p hp ht
      have hlt : m < p*m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul hz))
        hp.one_lt
      have he := congrFun hz' m
      rw [at_n,Pi.smul_apply,ih _ hlt,ih _ ((Nat.div_le_self m p).trans_lt hlt),
        mul_zero,ite_self,add_zero,smul_zero] at he
      exact he
    exact hc.1.2 _ (fun h => ht (Nat.coprime_mul_iff_left.mp h).1)
lemma Eigen.ext (hc : Eigen k χ c) (hd : Eigen k χ d)
    (he : ∀ p : ℕ, p.Prime → p.Coprime M → c p = d p) : c = d := by
  apply sub_eq_zero.mp
  refine first_coeff (Submodule.sub_mem _ hc.mem hd.mem) ?_ (by simp [hc.one,hd.one])
  intro p hp h
  refine ⟨c p,?_⟩
  have hh : apply k p χ (c-d) = apply k p χ c - apply k p χ d := by
    funext n
    simp only [at_n,Pi.sub_apply]
    split <;> ring
  rw [hh,hc.eigen p hp h,hd.eigen p hp h,he p hp h,smul_sub]
lemma normalize (hc : c ∈ nebSpace k χ)
    (ho : ∀ p : ℕ, p.Prime → p.Coprime M → ∃ z : ℂ, apply k p χ c = z • c)
    (hn : c ≠ 0) : Eigen k χ ((c 1)⁻¹ • c) := by
  have ht : c 1 ≠ 0 := fun he => hn (first_coeff hc ho he)
  refine ⟨Submodule.smul_mem _ _ hc,by simp [ht],fun p hp h => ?_⟩
  obtain ⟨z,hz⟩ := ho p hp h
  have he := congrFun hz 1
  rw [at_n,mul_one,ite_eq_right hp.not_dvd_one,add_zero,Pi.smul_apply,smul_eq_mul] at he
  have hs : apply k p χ ((c 1)⁻¹ • c) = (c 1)⁻¹ • apply k p χ c := by
    funext n
    simp only [at_n,Pi.smul_apply,smul_eq_mul]
    split <;> ring
  rw [hs,hz,Pi.smul_apply,smul_eq_mul,he,mul_comm z,inv_mul_cancel_left₀ ht,smul_comm]
theorem invariant_eigen (hM : 5 ≤ M) (hk : 0 < k) {S : Submodule ℂ (nebSpace k χ)}
    (hs : Invariant (action hk χ) S) (hn : S ≠ ⊥) :
    ∃ a ∈ S, Eigen k χ a.val := by
  have := neb_finite hM k χ
  obtain ⟨a,ha,hne,ht⟩ := simultaneous (commuting hk χ) hs hn
  refine ⟨_,Submodule.smul_mem _ (a.val 1)⁻¹ ha,normalize a.property ?_
    (fun he => hne (Subtype.ext he))⟩
  intro p hp h
  obtain ⟨z,hz⟩ := ht ⟨p,hp,h⟩
  exact ⟨z,congrArg Subtype.val hz⟩
end GLPrime.Registry.Operators
end
end

-- Hecke.Twist
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
omit [NeZero M] in
lemma char_square (hs : ψ^2 = 1) (h : p.Coprime M) : ψ p * ψ p = 1 := by
  rw [← sq]
  let g : (ZMod M)ˣ := ((ZMod.isUnit_iff_coprime _ _).mpr h).unit
  change (ψ g)^2 = 1
  rw [← MulChar.pow_apply_coe,hs,MulChar.one_apply_coe]
lemma Eigen.twist (hc : Eigen k χ c) (hs : ψ^2 = 1) : Eigen k χ (DM.twist c ψ) := by
  refine ⟨neb_twist hc.mem hs,by simp [DM.twist,hc.one],fun p hp h => ?_⟩
  funext n
  have hh := congrFun (hc.eigen p hp h) n
  rw [Pi.smul_apply,smul_eq_mul] at hh
  rw [at_n,Pi.smul_apply,smul_eq_mul,DM.twist,DM.twist,DM.twist,DM.twist,Nat.cast_mul,map_mul,
    mul_mul_mul_comm (c p),← hh,at_n,add_mul]
  congr 1
  split
  · rename_i hd
    have ht : ψ (n/p:ℕ) = ψ p * ψ n := by
      conv_rhs => rhs; rw [← Nat.mul_div_cancel' hd,Nat.cast_mul,map_mul]
      rw [← mul_assoc,char_square hs h,one_mul]
    rw [ht]
    ring
  rw [zero_mul]
lemma Eigen.fixed (hc : Eigen k χ c) (hs : ψ^2 = 1)
    (h : ∀ p : ℕ, p.Prime → p.Coprime M → c p * ψ p = c p) : DM.twist c ψ = c :=
  (hc.twist hs).ext hc h
end GLPrime.Registry.Operators
end
end

-- Pairing.Regular
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
lemma adapted_formula (hc : c ∈ principal M k) {a b t d : ℤ}
    (hγ : a*d-b*t = 1) (ht : ((M^2:ℕ):ℤ) ∣ t) (hd : (d:ZMod M) = 1) (hz : 0 < z.im) :
    series c ((a*z+b)/(t*z+d)) = (t*z+d)^k * series c z := by
  obtain ⟨u,rfl⟩ := ht
  rw [Nat.cast_pow,sq] at hγ ⊢
  have he : a*d - ((M:ℤ)*b)*((M:ℤ)*u) = 1 := by linear_combination hγ
  let G : SL := ⟨!![a,(M:ℤ)*b;(M:ℤ)*u,d],by simp [Matrix.det_fin_two,he]⟩
  have hg : label M G = 1 := by
    have ha := inverse_mod he (dvd_mul_right (M:ℤ) _)
    rw [hd,mul_one] at ha
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    change (G i j:ZMod M) = (1 : Matrix (Fin 2) (Fin 2) (ZMod M)) i j
    fin_cases i <;> fin_cases j <;> simp [G,hd,ha,ZMod.natCast_self]
  have hh := slash_val (hc.2.law G hg) ⟨_,DM.dil_pos M hz⟩
  rw [onH,onH,Registry.top,DM.image_eq,DM.top,ModularGroup.denom_apply,zpow_natCast,
    coe_mk] at hh
  have hm : (M:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [show G 0 0 = a from rfl,show G 0 1 = (M:ℤ)*b from rfl,
    show G 1 0 = (M:ℤ)*u from rfl,show G 1 1 = d from rfl] at hh
  push_cast at hh ⊢
  rw [mul_div_cancel_left₀ _ hm,
    show (M:ℂ)*u*(M*z)+d = (M:ℂ)*M*u*z+d by ring,
    show (a:ℂ)*(M*z)+M*b = M*(a*z+b) by ring,
    mul_div_assoc, mul_div_cancel_left₀ _ hm] at hh
  exact hh
lemma regular (hc : c ∈ principal M k) (hn : M^2 ∣ n) :
    ∃ C, DM.Regular n k C c := by
  obtain ⟨C,hC⟩ := principal_moderate hc
  refine ⟨_,hc.1,hC,fun G hG τ => ?_⟩
  obtain ⟨ht,hd⟩ := lower_zero G hG
  have he := G.property
  rw [Matrix.det_fin_two] at he
  have hm := dvd_trans (dvd_pow_self M (by decide : (2:ℕ) ≠ 0)) hn
  have hd' : (G 1 1:ZMod M) = 1 := by
    simpa using weaken (v:=1) hm (by simpa using hd : (G 1 1:ZMod n) = (↑(1:ℤ):ZMod n))
  rw [image_eq,DM.top,ModularGroup.denom_apply]
  exact adapted_formula hc he ((show ((M^2:ℕ):ℤ) ∣ n by exact_mod_cast hn).trans ht) hd' τ.im_pos
lemma limits (hc : c ∈ principal M k) (hd : d ∈ principal M k) :
    Tendsto (heat0 k c d) (𝓝[>] (0:ℝ)) (𝓝 (main k c d)) := by
  obtain ⟨C,hC⟩ := regular hc dvd_rfl
  obtain ⟨D,hD⟩ := regular hd dvd_rfl
  exact heat_limit (hC.mono (le_max_left C D)) (hD.mono (le_max_right C D))
end GLPrime.Registry.Operators
end
end

-- Pairing.Dual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
variable {t : ℝ}
lemma heat_add (hc : Fourier c) (hd : Fourier d) (he : Fourier e)
    {D : ℝ} (h : Moderate k C (series d)) (h' : Moderate k D (series e)) (ht : 0 < t) :
    heat0 k c (d+e) t = heat0 k c d t + heat0 k c e t := by
  rw [heat0,heat,heat0,heat,heat0,heat,← mul_add,
    ← (hsumm hc hd h ht).tsum_add (hsumm hc he h' ht)]
  exact congrArg _ (tsum_congr fun m => by simp [lterm,mul_add,add_mul])
lemma heat_scale (k : ℕ) (c d : ℕ → ℂ) (z : ℂ) (t : ℝ) :
    heat0 k c (z • d) t = conj z * heat0 k c d t := by
  rw [heat0,heat,heat0,heat,mul_left_comm (conj z)]
  apply congrArg ((t:ℂ)^k * ·)
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [lterm,Pi.smul_apply,smul_eq_mul,map_mul]
  ring
lemma main_add (hc : c ∈ principal M k) (hd : d ∈ principal M k)
    (he : e ∈ principal M k) :
    main k c (d+e) = main k c d + main k c e := by
  obtain ⟨C,hC⟩ := principal_moderate hd
  obtain ⟨D,hD⟩ := principal_moderate he
  apply tendsto_nhds_unique (limits hc (Submodule.add_mem _ hd he))
  refine ((limits hc hd).add (limits hc he)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (heat_add hc.1 hd.1 he.1 hC hD ht).symm
lemma main_scale (hc : c ∈ principal M k) (hd : d ∈ principal M k) (z : ℂ) :
    main k c (z • d) = conj z * main k c d := by
  apply tendsto_nhds_unique (limits hc (Submodule.smul_mem _ z hd))
  exact ((limits hc hd).const_mul (conj z)).congr fun t => (heat_scale k c d z t).symm
def functional (hc : c ∈ principal M k) : unitPart M k →ₗ[ℂ] ℂ where
  toFun d := conj (main k c d.val)
  map_add' x y := by
    change conj (main k c (x.val+y.val)) = _
    rw [main_add hc x.property.1 y.property.1,map_add]
  map_smul' z x := by
    change conj (main k c (z • x.val)) = _
    rw [main_scale hc x.property.1,map_mul,starRingEnd_self_apply]
    rfl
end GLPrime.Registry.Operators
end
end

-- Pairing.Transfer
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
variable {t : ℝ}
lemma heat_symm (k : ℕ) (c d : ℕ → ℂ) (t : ℝ) :
    heat0 k c d t = conj (heat0 k d c t) := by
  rw [heat0,heat,heat0,heat,map_mul,map_pow,Complex.conj_ofReal,Complex.conj_tsum]
  apply congrArg ((t:ℂ)^k * ·)
  refine tsum_congr fun m => ?_
  simp only [lterm,map_mul,starRingEnd_self_apply,← Complex.exp_conj,
    map_neg,map_natCast,map_ofNat,Complex.conj_ofReal]
  ring
lemma heat_apply [NeZero p] (hc : Fourier c) (hd : Fourier d)
    (hm : Moderate k C (series c)) (ht : 0 < t) (χ : DirichletCharacter ℂ M) :
    heat0 k c (apply k p χ d) t =
      heat0 k c (thin p d) t + conj (χ p * (p:ℂ)^(k-1)) * heat0 k c (DM.stretch p d) t := by
  rw [heat_symm,heat_symm k c (thin p d),heat_symm k c (DM.stretch p d),← map_mul,← map_add]
  apply congrArg (conj : ℂ → ℂ)
  rw [heat0,heat,heat0,heat,heat0,heat,mul_left_comm (χ p * (p:ℂ)^(k-1)),← mul_add]
  apply congrArg ((t:ℂ)^k * ·)
  rw [← tsum_mul_left,← (hsumm (hd.thin p) hc hm ht).tsum_add
    ((hsumm (hd.stretch p) hc hm ht).mul_left _)]
  exact tsum_congr fun m => by simp [lterm,apply,add_mul,mul_assoc]
variable [NeZero p]
lemma heat_stretch (k : ℕ) (c d : ℕ → ℂ) (t : ℝ) :
    (p:ℂ)^k * heat0 k (DM.stretch p c) d t = heat0 k c (thin p d) (p*t) := by
  have hs : Function.support (lterm (DM.stretch p c) d t) ⊆ Set.range (fun m => p*m) := by
    intro m hm
    rcases em (p ∣ m) with ⟨i,hi⟩|h'
    · exact ⟨i,hi.symm⟩
    exact False.elim (hm (by simp [lterm,DM.stretch,h']))
  rw [heat0,heat,heat0,heat,← (mul_right_injective₀ (NeZero.ne p)).tsum_eq hs,
    Complex.ofReal_mul,Complex.ofReal_natCast,mul_pow,← mul_assoc]
  apply congrArg ((p:ℂ)^k * (t:ℂ)^k * ·)
  refine tsum_congr fun m => ?_
  simp only [lterm,thin,stretch_eq,Nat.cast_mul]
  ring_nf
lemma heat_pull (k : ℕ) (c d : ℕ → ℂ) (t : ℝ) :
    (p:ℂ)^k * heat0 k c (DM.stretch p d) t = heat0 k (thin p c) d (p*t) := by
  have hh := congrArg (conj : ℂ → ℂ) (heat_stretch (p:=p) k d c t)
  rw [map_mul,map_pow,map_natCast] at hh
  rw [heat_symm,hh,← heat_symm]
end GLPrime.Registry.Operators
end
end

-- Pairing.Adjoint
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
lemma adjoint_limit [NeZero n] (hk : 0 < k) (hc : Eigen k χ c) (hd : d ∈ nebSpace k χ)
    (hp : p.Prime) (h : p.Coprime M) (hr : Regular n k C d)
    (hl : Nice n k (lower p (series c))) (hu : Nice n k (raise p (series c))) :
    n * main k c (apply k p χ d) =
      (p:ℂ)^k * dot n k (raise p (series c)) (series d) +
      (conj (χ p)/p) * dot n k (lower p (series c)) (series d) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp' : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp₀ : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨_,hm⟩ := principal_moderate hc.mem.1.1
  have h₁ := (dot_limit hu hr.nice).comp (scale_tends hp')
  have h₂ := (dot_limit hl hr.nice).comp (up_tends hp.pos)
  apply tendsto_nhds_unique ((limits hc.mem.1.1 (preserve hd hk hp h).1.1).const_mul _)
  refine ((h₁.const_mul ((p:ℂ)^k)).add (h₂.const_mul (conj (χ p)/p))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have ht' := div_pos ht hp'
  have ht'' := mul_pos hp' ht
  simp only [Function.comp_apply,raise_axis hc.mem.1.1.1 hr.summ hr.bound n p ht',
    lower_axis hc.mem.1.1.1 hr.summ hr.bound hl hr.nice ht'']
  rw [heat_apply hc.mem.1.1.1 hr.summ hm ht,← heat_pull,mul_left_comm ((p:ℂ)^k),
    heat_stretch,mul_div_cancel₀ _ hp'.ne',map_mul,map_pow,map_natCast (starRingEnd ℂ)]
  have he : (p:ℂ)^k = p * (p:ℂ)^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel hk]
  rw [he]
  field_simp
lemma adjoint_algebra {A B X Y t u : ℂ} (hp : p.Prime) (hk : 0 < k)
    (hu : u*conj u = 1) (h₁ : t*A = X + u * (p:ℂ)^(k-1) * Y)
    (h₂ : X = (u * (p:ℂ)^k) * Y)
    (h₃ : B = (p:ℂ)^k * Y + (conj u / p) * X) : u*B = t*A := by
  have hp₀ : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : (p:ℂ)^k = p * (p:ℂ)^(k-1) := by rw [← pow_succ',Nat.sub_add_cancel hk]
  rw [h₃,mul_add,← mul_assoc u,← h₂,← mul_assoc u,← mul_div_assoc,hu,h₁]
  congr 1
  rw [h₂,he]
  field_simp
end GLPrime.Registry.Operators
end
end

-- Pairing.Relations
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
theorem Eigen.adjoint (hc : Eigen k χ c) (hk : 2 ≤ k) (hd : d ∈ nebSpace k χ)
    (hp : p.Prime) (h : p.Coprime M) :
    main k c (apply k p χ d) = conj (c p) * main k c d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let n := p*M^2
  have : NeZero n := ⟨(mul_pos hp.pos (pow_pos (NeZero.pos M) 2)).ne'⟩
  have hn : M^2 ∣ n := dvd_mul_left _ _
  have h₀ : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hχ : ‖χ p‖ = 1 := χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr h).unit
  have hz := left_ne_zero_of_mul ((DM.conj_norm hχ).trans_ne one_ne_zero)
  have f := hc.form hk
  obtain ⟨C,hC⟩ := regular hc.mem.1.1 hn
  obtain ⟨D,hD⟩ := regular hd.1.1 hn
  have ha := hC.mono (le_max_left C D)
  have hb := hD.mono (le_max_right C D)
  have h₁ := dot_hecke f hp dvd_rfl ha hb
  have h₂ := dot_bridge f dvd_rfl (h.pow_right 2) dvd_rfl hb.nice (neb_rule hd)
    (by simp [neb])
  have h₃ := adjoint_limit (by omega) hc hd hp h hb (nice_lower f dvd_rfl) (nice_raise f dvd_rfl)
  rw [dot_main ha hb,up_nat] at h₁
  rw [up_nat] at h₂
  have he := adjoint_algebra hp (by omega) (DM.conj_norm hχ) h₁ h₂ h₃
  have ht := self_prime f hp (h.pow_right 2)
  rw [up_nat] at ht
  apply mul_left_cancel₀ h₀
  apply mul_left_cancel₀ hz
  rw [he]
  calc
    _ = (χ p * conj (c p)) * ((n:ℂ) * main k c d) := congrArg (· * _) ht
    _ = _ := by ring
theorem Eigen.distinct (hc : Eigen k χ c) (hd : Eigen k χ d) (hk : 2 ≤ k)
    (hne : c ≠ d) : main k c d = 0 := by
  by_contra hh
  apply hne
  apply hc.ext hd
  intro p hp h
  have ht := hc.adjoint hk hd.mem hp h
  rw [hd.eigen p hp h,main_scale hc.mem.1.1 hd.mem.1.1] at ht
  exact (starRingEnd ℂ).injective (mul_right_cancel₀ hh ht.symm)
lemma Eigen.diagonal (hc : Eigen k χ c) (hk : 2 ≤ k) : main k c c ≠ 0 :=
  main_nonzero (hc.form hk)
end GLPrime.Registry.Operators
end
end

-- Pairing.Orthogonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
lemma different_character (hc : c ∈ nebSpace k χ) (hd : d ∈ nebSpace k ψ)
    (hne : χ ≠ ψ) : main k c d = 0 := by
  obtain ⟨C,hC⟩ := regular hc.1.1 dvd_rfl
  obtain ⟨D,hD⟩ := regular hd.1.1 dvd_rfl
  have ha := hC.mono (le_max_left C D)
  have hb := hD.mono (le_max_right C D)
  by_contra hn
  apply hne
  refine MulChar.ext fun g => ?_
  obtain ⟨G,ht,hx⟩ := DM.diamond (dvd_pow_self M (by decide : (2:ℕ) ≠ 0)) g
  have hh := dot_move ha.nice hb.nice ha.nice hb.nice G _
    (fun τ => dot_symm G τ ((neb_rule hc).apply G ht τ) ((neb_rule hd).apply G ht τ))
  rw [dot_main ha hb,neb,neb,hx] at hh
  have h₀ : ((M^2:ℕ):ℂ) * main k c d ≠ 0 := mul_ne_zero (by exact_mod_cast NeZero.ne _) hn
  have ho := mul_right_cancel₀ h₀ ((one_mul _).trans hh)
  exact mul_right_cancel₀ (right_ne_zero_of_mul
    ((DM.conj_norm (ψ.unit_norm_eq_one g)).trans_ne one_ne_zero))
    (ho.symm.trans (DM.conj_norm (ψ.unit_norm_eq_one g)).symm)
structure Packet (M k : ℕ) [NeZero M] where
  char : DirichletCharacter ℂ M
  seq : ℕ → ℂ
  eigen : Eigen k char seq
namespace Packet
def vector (a : Packet M k) : unitPart M k := ⟨a.seq,a.eigen.mem.1⟩
def form (a : Packet M k) : unitPart M k →ₗ[ℂ] ℂ := functional a.eigen.mem.1.1
lemma self (hk : 2 ≤ k) (a : Packet M k) : a.form a.vector ≠ 0 :=
  (map_ne_zero (starRingEnd ℂ)).mpr (a.eigen.diagonal hk)
lemma away (hk : 2 ≤ k) {a b : Packet M k} (hn : a ≠ b) : a.form b.vector = 0 := by
  rcases a with ⟨χ,c,hc⟩
  rcases b with ⟨ψ,d,hd⟩
  change conj (main k c d) = 0
  by_cases h : χ = ψ
  · subst ψ
    rw [hc.distinct hd hk (by rintro rfl; exact hn rfl),map_zero]
  rw [different_character hc.mem hd.mem h,map_zero]
end Packet
end GLPrime.Registry.Operators
end
end

-- Pairing.Annihilator
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
def kernel (k : ℕ) (χ : DirichletCharacter ℂ M) : Submodule ℂ (nebSpace k χ) := {
  carrier := {x | ∀ c : ℕ → ℂ, Eigen k χ c → main k c x.val = 0}
  zero_mem' := by
    intro c hc
    simpa using main_scale hc.mem.1.1 hc.mem.1.1 0
  , add_mem' := by
    intro x y hx hy c hc
    rw [Submodule.coe_add,main_add hc.mem.1.1 x.property.1.1 y.property.1.1,
      hx _ hc,hy _ hc,add_zero]
  smul_mem' := by
    intro z x hx c hc
    rw [Submodule.coe_smul_of_tower,main_scale hc.mem.1.1 x.property.1.1,hx _ hc,mul_zero]
}
lemma kernel_zero (hM : 5 ≤ M) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ M) :
    kernel k χ = ⊥ := by
  have hs : Invariant (action (show 0 < k by omega) χ) (kernel k χ) := by
    intro p x hx c hc
    change main k c (apply k p.val χ x.val) = 0
    rw [hc.adjoint hk x.property p.property.1 p.property.2,hx _ hc,mul_zero]
  by_contra hn
  obtain ⟨a,ha,h⟩ := invariant_eigen hM _ hs hn
  exact h.diagonal hk (ha _ h)
namespace Packet
lemma independent (M : ℕ) [NeZero M] (hk : 2 ≤ k) :
    LinearIndependent ℂ (vector (M:=M) (k:=k)) := by
  rw [linearIndependent_iff']
  intro S z hz a ha
  have hh := congrArg a.form hz
  rw [map_sum,map_zero,sum_eq_single_of_mem a ha] at hh
  · rw [map_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right (a.self hk)
  intro b _ hb
  rw [map_smul,away hk (Ne.symm hb),smul_zero]
lemma finite (hM : 5 ≤ M) (hk : 2 ≤ k) : Finite (Packet M k) := by
  have := unitPart_finite hM k
  exact (independent M hk).finite
def part (χ : DirichletCharacter ℂ M) (x : unitPart M k) : unitPart M k :=
  ⟨_,(component_mem x.property χ).1⟩
lemma part_sum (x : unitPart M k) :
    ∑ χ : DirichletCharacter ℂ M, part χ x = (M.totient:ℂ) • x := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact component_sum x.property
lemma part_zero (a : Packet M k) (x : unitPart M k) (hx : a.form x = 0) :
    a.form (part a.char x) = 0 := by
  have hh := congrArg a.form (part_sum x)
  rw [map_sum,map_smul,hx,smul_zero,sum_eq_single a.char] at hh
  · exact hh
  · intro ψ _ hψ
    exact (congrArg (conj : ℂ → ℂ) (different_character a.eigen.mem (component_mem x.property ψ)
      hψ.symm)).trans (map_zero _)
  simp
theorem separates (hM : 5 ≤ M) (hk : 2 ≤ k) {x : unitPart M k}
    (hx : ∀ a : Packet M k, a.form x = 0) : x = 0 := by
  have hχ (χ : DirichletCharacter ℂ M) : part χ x = 0 := by
    let y : nebSpace k χ := ⟨_, component_mem x.property χ⟩
    have hy : y ∈ kernel k χ := by
      intro c hc
      apply (starRingEnd ℂ).injective
      rw [map_zero]
      exact part_zero ⟨χ,c,hc⟩ x (hx _)
    rw [kernel_zero hM hk] at hy
    exact Subtype.ext (congrArg (fun t : nebSpace k χ => t.val) (show y = 0 from hy))
  have ht := part_sum x
  simp only [hχ,sum_const_zero] at ht
  exact (smul_eq_zero.mp ht.symm).resolve_left
    (by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos M)).ne')
end Packet
end GLPrime.Registry.Operators
end
end

-- Pairing.Basis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
namespace Packet
lemma spans (hM : 5 ≤ M) (hk : 2 ≤ k) :
    ⊤ ≤ Submodule.span ℂ (Set.range (vector (M:=M) (k:=k))) := by
  have := unitPart_finite hM k
  have := finite hM hk
  let _ := Fintype.ofFinite (Packet M k)
  have h : Function.Injective (LinearMap.pi (form (M:=M) (k:=k))) := by
    intro x y he
    apply sub_eq_zero.mp
    apply separates hM hk
    intro a
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun he a)
  have he := LinearMap.finrank_le_finrank_of_injective h
  rw [Module.finrank_pi] at he
  apply le_of_eq
  symm
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (independent M hk)]
  exact le_antisymm (independent M hk).fintype_card_le_finrank he
def basis (hM : 5 ≤ M) (hk : 2 ≤ k) : Module.Basis (Packet M k) ℂ (unitPart M k) :=
  Module.Basis.mk (independent M hk) (spans hM hk)
lemma basis_val (hM : 5 ≤ M) (hk : 2 ≤ k) (a : Packet M k) :
    basis hM hk a = a.vector := by simp [basis]
def twist (hs : ψ^2 = 1) (a : Packet M k) : Packet M k :=
  ⟨a.char,DM.twist a.seq ψ,a.eigen.twist hs⟩
lemma twist_vector (hs : ψ^2 = 1) (a : Packet M k) :
    twister ψ k a.vector = (a.twist hs).vector := Subtype.ext (twister_val _ _)
lemma twisted_basis (hM : 5 ≤ M) (hk : 2 ≤ k) (hs : ψ^2 = 1) (a : Packet M k) :
    twister ψ k (basis hM hk a) = basis hM hk (a.twist hs) := by
  rw [basis_val,basis_val,twist_vector hs]
lemma fixed_iff (hs : ψ^2 = 1) (a : Packet M k) :
    a.twist hs = a ↔ DM.twist a.seq ψ = a.seq := by
  constructor
  · intro h
    exact congrArg seq h
  rcases a with ⟨χ,c,hc⟩
  change DM.twist c ψ = c → _
  intro h
  unfold twist
  simp only
  congr
end Packet
end GLPrime.Registry.Operators
end
end

-- Pairing.Fixed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Operators
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM
variable {p q M : ℕ} {χ ψ : DirichletCharacter ℂ M} {c d e : ℕ → ℂ} {C : ℝ}
variable [NeZero M]
open UpperHalfPlane ModularForm
open scoped UpperHalfPlane MatrixGroups ModularForm Matrix
def FixedPackets (k : ℕ) (ψ : DirichletCharacter ℂ M) :=
  {a : Packet M k // DM.twist a.seq ψ = a.seq}
lemma fixed_finite (hM : 5 ≤ M) (hk : 2 ≤ k) (ψ : DirichletCharacter ℂ M) :
    Finite (FixedPackets k ψ) := by
  have := Packet.finite hM hk
  unfold FixedPackets
  infer_instance
theorem trace_twister (hM : 5 ≤ M) (hk : 2 ≤ k) (hs : ψ^2 = 1) :
    LinearMap.trace ℂ _ (twister ψ k) = (Nat.card (FixedPackets k ψ):ℂ) := by
  have := Packet.finite hM hk
  let _ := Fintype.ofFinite (Packet M k)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Packet.basis hM hk)]
  simp only [Matrix.trace,Matrix.diag_apply,LinearMap.toMatrix_apply,
    Packet.twisted_basis hM hk hs,Module.Basis.repr_self,Finsupp.single_apply,Packet.fixed_iff]
  unfold FixedPackets
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Finset.sum_boole]
theorem count_packets {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Atlas M ι)
    (hM : 5 ≤ M) (hk : 2 ≤ k) (hs : ψ^2 = 1) :
    ‖C.rankSum k ψ‖ = Nat.card (FixedPackets k ψ) := by
  rw [← C.twist_trace ψ hM k,trace_twister hM hk hs,Complex.norm_natCast]
omit [NeZero M] in
lemma change_square {N : ℕ} {φ : DirichletCharacter ℂ N} (h : N ∣ M) (hs : φ^2 = 1) :
    φ.changeLevel h ^ 2 = 1 := by rw [← map_pow,hs,map_one]
end GLPrime.Registry.Operators
end
end

-- Classification.Correspondence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Operators
variable [NeZero M] {χ : DirichletCharacter ℂ M}
variable (r : Ray (O.modIdeal M) e l)
variable (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hn : ψ ≠ 1)
include he h hl hψ hs ho in
lemma Ray.eigen :
    Eigen (l+1) (Ray.neb O r ψ h) (weightSum r.value) :=
  eigen_of_form (Ray.form O r he h hl hψ hs ho) (fun _ => Ray.vanish O r h)
include he h hl hψ hs ho in
lemma Ray.invariant : DM.twist (weightSum r.value) (ψ.changeLevel h) = weightSum r.value := by
  refine (Ray.eigen O r he h hl hψ hs ho).fixed (change_square h hs) ?_
  intro p hp hc
  have hh : ψ.changeLevel h p = ψ p := by
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ h hc.isCoprime
  rw [hh]
  by_cases hv : ψ p = 1
  · rw [hv,mul_one]
  rw [Ray.supported O r h hψ hs ho hp hc hv,zero_mul]
def thetaMap (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (x : Labels (O.modIdeal M) e l) : FixedPackets (l+1) (ψ.changeLevel h) :=
  let r := buildRay (O.emb_inj e) hl x
  ⟨⟨_,_,Ray.eigen O r he h hl hψ hs ho⟩,Ray.invariant O r he h hl hψ hs ho⟩
include hn in
theorem theta_bijective (hM : 5 ≤ M) (ht : N * 3 ∣ M) :
    Function.Bijective (thetaMap O he h hl hψ hs ho) := by
  have hk : 2 ≤ l+1 := by omega
  have := fixed_finite hM hk (ψ.changeLevel h)
  rw [Nat.bijective_iff_injective_and_card]
  constructor
  · intro x y hxy
    exact theta_injective O (O.emb_inj e) hl (O.mod_ne (NeZero.pos M) h)
      (O.big_mod ht) hψ hs ho
      (congrArg (fun f : FixedPackets (l+1) (ψ.changeLevel h) => f.val.seq) hxy)
  obtain ⟨ι,⟨_⟩,⟨C⟩⟩ := atlas_exists hM
  have hh := count_packets C hM hk (change_square h hs)
  rw [Nat.cast_add,Nat.cast_one,C.trace_count O e l ht hψ hs ho hn hM hl] at hh
  exact_mod_cast hh
include hn hψ hs in
theorem fixed_odd (hM : 5 ≤ M) (hk : 2 ≤ k) (a : FixedPackets k (ψ.changeLevel h)) :
    ψ.Odd := by
  rcases ψ.even_or_odd with h'|h'
  · obtain ⟨ι,⟨_⟩,⟨C⟩⟩ := atlas_exists hM
    have hh := count_packets C hM hk (change_square h hs)
    rw [C.even_zero h hψ hs h' hn hM (by exact_mod_cast hk),norm_zero] at hh
    have hpos := Nat.card_pos_iff.mpr
      (show Nonempty (FixedPackets k (ψ.changeLevel h)) ∧ Finite _ from
        ⟨⟨a⟩,fixed_finite hM hk (ψ.changeLevel h)⟩)
    exact False.elim (hpos.ne (by exact_mod_cast hh))
  exact h'
end GLPrime.Registry
end
end

-- Classification.Theorem
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Dihedral
open DM (Fourier)
variable {c d : ℕ → ℂ} {B : ℝ}
open Operators
variable [NeZero M] {χ : DirichletCharacter ℂ M}
variable (r : Ray (O.modIdeal M) e l)
variable (he : O.Oriented e) (h : N ∣ M) (hl : 0 < l)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hn : ψ ≠ 1)
open GLPrime.Line
open HolShift (absolute)
def SplitModel (M k : ℕ) (ψ : DirichletCharacter ℂ N) (c : ℕ → ℂ) : Prop :=
  AtCusps k M c ∧
  ∀ m : ℕ, 0 < m → ∃ (φ : DirichletCharacter ℂ (M^2)) (d : ℕ → ℂ),
    OGP.Form (M^2) (Dihedral.weight k m) φ d ∧ ∀ p : ℕ, p.Prime → p.Coprime M →
      normalized (Dihedral.weight k m) d p =
      if ψ p = 1 then ↑(2 * Real.cos (m*CM.angle (absolute k c p))) else 0
include he h hl hψ hs ho in
lemma Ray.model : SplitModel M (l+1) ψ (weightSum r.value) := by
  refine ⟨Ray.all_cusps O r he h hl hψ hs ho,fun m hm => ?_⟩
  rw [Dihedral.weight,Nat.add_sub_cancel]
  exact ⟨_,_,Ray.form O (Ray.derived O r h hm) he h (by positivity) hψ hs ho,
    fun p hp hc => Ray.mode O r h hm hp hc hψ hs ho⟩
include hψ hs hn in
theorem model_of_fixed (hM : 5 ≤ M) (ht : N*3 ∣ M) (hl : 0 < l)
    (a : FixedPackets (l+1) (ψ.changeLevel h)) : SplitModel M (l+1) ψ a.val.seq := by
  have ho := fixed_odd h hψ hs hn hM (by omega) a
  obtain ⟨K,_,_,⟨O⟩⟩ := order_exists (fundamental hψ hs ho)
  obtain ⟨e,he⟩ := O.orientation
  obtain ⟨x,rfl⟩ := (theta_bijective O he h hl hψ hs ho hn hM ht).2 a
  exact Ray.model O (buildRay (O.emb_inj e) hl x) he h hl hψ hs ho
include hψ hs hn in
theorem model_of_eigen (hM : 5 ≤ M) (ht : N*3 ∣ M) (hk : 2 ≤ k)
    (hc : Eigen k χ c) (htw : ∀ p : ℕ, p.Prime → p.Coprime M → c p * ψ p = c p) :
    SplitModel M k ψ c := by
  cases k with
  | zero => omega
  | succ l =>
    have hd := dvd_trans (dvd_mul_right _ _) ht
    have hh := hc.fixed (change_square hd hs) (by
      intro p hp h
      have hu : ψ.changeLevel hd p = ψ p := by
        simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd h.isCoprime
      rw [hu];exact htw _ hp h)
    exact model_of_fixed hd hψ hs hn hM ht (by omega : 0 < l) ⟨⟨_,_,hc⟩,hh⟩
end GLPrime.Registry
end
end

-- Classification.Prepare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM Operators GLPrime.Dihedral GLPrime.Mass
variable {M q f p t : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {Q : Quad f}
lemma eigen_at_level [NeZero N] (hf : Form N k χ a)
    (hu : ∀ n : ℕ, ¬ n.Coprime N → a n = 0) : Eigen k χ a := by
  obtain ⟨_,_,hb⟩ := hf.bound
  refine ⟨neb_of hf.summ (by have := hf.weight;omega) hb hu ?_,hf.one,fun p hp _ => ?_⟩
  · intro u v w d h hw z hz
    have hn : N ∣ N^2 := dvd_pow_self _ (by decide)
    exact hf.modular _ _ _ _ h ((show (N:ℤ) ∣ (N^2:ℕ) by exact_mod_cast hn).trans hw) _ hz
  funext n
  exact (at_all hf hp n).symm
lemma remove_bad (a : ℕ → ℂ) (h : ¬ n.Coprime q) : Exclude.remove q a n = 0 := by
  rw [Exclude.remove,DM.twist,MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h),
    mul_zero]
lemma removed_eigen [NeZero q] [NeZero N] (hf : Form N k χ a) (h : N ∣ q) :
    Eigen k (Exclude.neu q χ) (Exclude.remove (N*q^2) a) := by
  have he : Exclude.remove (N*q^2) a = Exclude.remove q a := by
    funext n
    by_cases hn : n.Coprime q
    · rw [Exclude.value _ ((hn.of_dvd_right h).mul_right (hn.pow_right 2)),Exclude.value _ hn]
    rw [remove_bad _ hn,remove_bad _ (fun ht => hn
      (ht.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)))]
  refine eigen_at_level (by rw [he]; exact Exclude.form hf) (fun _ => remove_bad _)
lemma reserve (hN : 0 < N) (hf : 0 < f) (t : ℕ) :
    ∃ q : ℕ, 0 < q ∧ N ∣ q ∧ 5 ≤ N*q^2 ∧ f*3 ∣ N*q^2 ∧
      ∀ p : ℕ, p.Prime → p.Coprime (N*q^2) → t < p := by
  let q := 5 * (N*(f*3)*t.factorial)
  have hq : 0 < q := by unfold q; positivity
  have hd : q ∣ N*q^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have h₁ : 5 ∣ q := dvd_mul_right _ _
  have h₂ : N*(f*3) ∣ q := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have h₃ : t.factorial ∣ q := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  refine ⟨q,hq,(dvd_mul_right _ _).trans h₂,
    Nat.le_of_dvd (by positivity) (h₁.trans hd),
    ((dvd_mul_left _ _).trans h₂).trans hd,fun p hp h => ?_⟩
  contrapose! h
  exact mt hp.coprime_iff_not_dvd.mp (not_not.mpr ((Nat.dvd_factorial hp.pos h).trans
    (h₃.trans hd)))
end GLPrime.Registry
end
end

-- Classification.Dihedral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP DM Operators GLPrime.Dihedral GLPrime.Mass
variable {M q f p t : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {Q : Quad f}
lemma primitive_square [NeZero f] (Q : Quad f) : Q.ψ.primitiveCharacter^2 = 1 := by
  apply DirichletCharacter.changeLevel_injective Q.ψ.conductor_dvd_level
  rw [map_pow,Q.ψ.changeLevel_primitiveCharacter,Q.order,map_one]
lemma primitive_ne (Q : Quad f) : Q.ψ.primitiveCharacter ≠ 1 := by
  intro he
  apply Q.nontrivial
  exact Q.ψ.changeLevel_primitiveCharacter.symm.trans (by rw [he,map_one])
lemma primitive_sigma (Q : Quad f) (h : p.Coprime f) :
    Q.ψ.primitiveCharacter p = 1 ↔ Q.sigma p := by
  have hh : Q.ψ.primitiveCharacter p = Q.ψ p := by
    simpa using Q.ψ.primitiveCharacter_apply_of_isCoprime h.isCoprime
  rw [hh,Quad.sigma,Quad.label,ite_eq_left h]
  split <;> simp_all
theorem model (hf : Form N k χ a) (hs : Q.Supports a) :
    ∃ M : ℕ, 0 < M ∧ f ∣ M ∧
      SplitModel M k Q.ψ.primitiveCharacter (Exclude.remove M a) := by
  have : NeZero f := ⟨Q.pos.ne'⟩
  have : NeZero N := ⟨hf.level.ne'⟩
  have : NeZero Q.ψ.conductor := ⟨Q.ψ.conductor_ne_zero⟩
  obtain ⟨t,ht⟩ := hs
  obtain ⟨q,hq,hN,hM,hd,hp⟩ := reserve hf.level Q.pos t
  have : NeZero q := ⟨hq.ne'⟩
  have h₁ := (dvd_mul_right _ _).trans hd
  have h₂ := (Nat.mul_dvd_mul Q.ψ.conductor_dvd_level (dvd_refl 3)).trans hd
  refine ⟨N*q^2,by positivity,h₁,model_of_eigen Q.ψ.primitiveCharacter_isPrimitive
    (primitive_square Q) (primitive_ne Q) hM h₂ hf.weight (removed_eigen hf hN) ?_⟩
  intro p hpr hc
  rw [Exclude.value _ hc]
  by_cases hσ : Q.sigma p
  · rw [(primitive_sigma Q (hc.of_dvd_right h₁)).mpr hσ,mul_one]
  rw [ht _ (hp _ hpr hc) hpr hσ,zero_mul]
theorem cusps : Dihedral.Cusps := by
  intro N k χ a hf f Q hs
  obtain ⟨M,hM,_,hh⟩ := model hf hs
  exact ⟨M,hM,hh.1⟩
theorem localCM : Dihedral.LocalCM := cusps.localCM
end GLPrime.Registry
end
end

-- Classification.Branches
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open OGP HolShift GLPrime.Local
variable {M q p : ℕ} {c d : ℕ → ℂ} {χ : DirichletCharacter ℂ N} {x y : ℂ}
lemma same_cm (hc : HasCM c) (h : ∀ n : ℕ, ¬ p ∣ n → d n = c n) (hp : p.Prime) :
    HasCM d := by
  obtain ⟨q,hq,ψ,hψ,hs,t,ht⟩ := hc
  refine ⟨q,hq,ψ,hψ,hs,t+p+1,fun n hn hpr => ?_⟩
  have hh : ¬p ∣ n := fun h => by have := (Nat.prime_dvd_prime_iff_eq hp hpr).mp h; omega
  rw [h _ hh,ht _ (by omega) hpr]
lemma cm_root (f : Form N k χ c) (hc : HasCM c) (hp : p.Prime) (hd : ¬p ∣ N)
    (he : x+y = c p) (hv : x*y = χ p*(p:ℂ)^(k-1)) : ‖x‖ = root k p := by
  have h := hp.coprime_iff_not_dvd.mpr hd
  refine unit_root (χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr h).unit)
    (root_pos k hp) ?_ (by rw [root_cast];exact hv) ?_
  · rw [he]
    exact OGP.Model.self_dual f hp h
  rw [he,← abs_mul_root f.weight hp]
  exact mul_le_mul_of_nonneg_right (localCM N k χ c f hc p hp hd) (root_pos k hp).le
theorem cm_local (f : Form N k χ c) (hc : HasCM c) (hp : p.Prime) (j : ℕ) :
    absolute k c (p^j) ≤ j+1 := by
  by_cases hd : p ∣ N
  · apply ramified_local f hp hd
    by_contra! ha
    obtain ⟨M,_,ht,ψ,b,β,g,hh,he,hv⟩ := descend_large f hp hd ha
    have hr := cm_root g (same_cm hc hh hp) hp (hp.coprime_iff_not_dvd.mp ht) he hv
    rw [← abs_mul_root f.weight hp] at hr
    exact (lt_mul_of_one_lt_left (root_pos k hp) ha).ne hr.symm
  obtain ⟨⟨x,y⟩,he,hv⟩ := RamanujanPeterssonGeneral.exists_roots (χ p) (c p) ((p:ℂ)^(k-1))
  have ht := f.good_power hp he hv (cm_root f hc hp hd he hv).le (cm_root f hc hp hd
    ((add_comm _ _).trans he) ((mul_comm _ _).trans hv)).le (root_sq k p) j
  exact le_of_sq_le_sq ht (by positivity)
end GLPrime.Registry
end
end

-- AngleLaw.Typical
section
noncomputable section
open Finset Filter OGP OGP.Gain.Pairs HolShift
open scoped Real Classical
namespace GLPrime.Law
theorem typical_reduction (h₀ : ∀ N : ℕ, 0 < N → TypicalMain N) (h₁ : RMSInput) : (
by
  classical
  exact
    let cusp := fun (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) =>
      let t := fun (z : ℂ) (n : ℕ) => a n * Complex.exp (2*Real.pi*Complex.I*n*z)
      let F := fun z => ∑' n, t z n
      a 0 = 0 ∧ a 1 = 1 ∧ (∀ z : ℂ, 0 < z.im → Summable (t z)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖F z‖ * z.im^((k : ℝ)/2) ≤ C) ∧
      (∀ u v w d : ℤ, u*d-v*w=1 → (N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
        F ((u*z+v)/(w*z+d)) = χ (d : ZMod N) * (w*z+d)^k * F z) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
        ∑ r ∈ (Nat.gcd m n).divisors, χ r * (r : ℂ)^(k-1) * a (m*n/(r^2)))
    let cm := fun (a : ℕ → ℂ) => ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p
    let coef := fun (k : ℕ) (a : ℕ → ℂ) (n : ℕ) => a n / Complex.ofReal (Real.rpow n (((k : ℝ)-1)/2))
    ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), 0 < N → 2 ≤ k → cusp N k χ a →
    ¬ cm a →
    ∀ (ζ : ℂ → ℂ) (θ : ℕ → ℝ),
    (∀ p : ℕ, Nat.Prime p → ¬ p ∣ N → ζ (χ p)^2 = χ p ∧ 0 ≤ θ p ∧ θ p ≤ Real.pi ∧
      (2 : ℂ) * Real.cos (θ p) * ζ (χ p) = coef k a p) →
    let ST := fun J : Set ℝ => (∫ x in J, (2/Real.pi)*(Real.sin x)^2)
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
    let y := Real.log (Real.log X)
    let v := y
    let A := fun n : ℕ => n.primeFactorsList.length
    ∃ S : Finset ℕ, (S.card : ℝ) ≤ C*X/y^(1/3 : ℝ) ∧ ∀ u ∈ Finset.Icc 1 ⌊X⌋₊, u ∉ S →
    let h := (u : ℤ)
    ∀ (J : Set ℝ) (j : ℤ), Set.OrdConnected J → J ⊆ Set.Icc 0 Real.pi →
    let P := (Finset.Icc 2 ⌊X⌋₊).filter (fun p : ℕ => Nat.Prime p ∧ ¬ p ∣ N ∧ θ p ∈ J ∧ 0 < (p : ℤ)+h ∧ (A ((p : ℤ)+h).toNat : ℤ) = j)
    |(∑ p ∈ P, Real.log p)/X - ST J * Real.exp (-((j : ℝ)-v)^2/(2*v))/Real.sqrt (2*Real.pi*v)| ≤ C/y^(3/4 : ℝ)
) := by
  classical
  dsimp only
  intro N k χ a hN hk hf hcm ζ θ hr
  obtain ⟨h₀',h₁',h₂,h₃,h₄,h₅⟩ := hf
  have f : Form N k χ a := ⟨hN,hk,h₀',h₁',h₂,h₃,h₄,h₅⟩
  exact typical hr (h₀ N hN) (h₁ N k χ a f hcm ζ θ hr)
end GLPrime.Law
end
end

-- Typical.Kernel
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
open ArithmeticFunction (vonMangoldt_apply_prime vonMangoldt_nonneg vonMangoldt_le_log)
def seq (x : ℝ) := Ioc 0 ⌊x⌋₊
lemma mem_seq (hx : 0 ≤ x) : n ∈ seq x ↔ 0 < n ∧ (n:ℝ) ≤ x := by
  rw [seq,mem_Ioc,Nat.le_floor_iff hx]
lemma seq_nat (n : ℕ) : seq n = Ioc 0 n := by rw [seq,Nat.floor_natCast]
lemma size (hx : 0 ≤ x) : ((seq x).card:ℝ) ≤ x := by
  simpa [seq] using Nat.floor_le hx
lemma one (hz : ‖z‖ = 1) (n : ℕ) : ‖multiplicity z n‖ = 1 := by
  rw [multiplicity,norm_pow,hz,one_pow]
lemma at_prime (hp : p.Prime) (z : ℂ) : multiplicity z p = z := by
  simp [multiplicity,omega,Nat.primeFactorsList_prime hp]
lemma prime_cost (hz : ‖z‖ = 1) (n : ℕ) :
    ‖multiplicity z n * Λ n - z * mark n‖ ≤ Λ n - mark n := by
  by_cases hp : n.Prime
  · rw [at_prime hp,mark,ite_eq_left hp,vonMangoldt_apply_prime hp,sub_self,sub_self,norm_zero]
  rw [mark,ite_eq_right hp,Complex.ofReal_zero,mul_zero,sub_zero,sub_zero,norm_mul,one hz,
    one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
def kernel (z : ℂ) (s q b : ℕ) :=
  ∑ n ∈ AP.allLine s q b, multiplicity z n * (Λ n:ℂ)
lemma prime_adjust (hz : ‖z‖ = 1) (hs : 16 ≤ s) (q b : ℕ) :
    ‖kernel z s q b - z * (∑ n ∈ AP.allLine s q b, mark n : ℝ)‖ ≤ 2*√s*log s^2 := by
  let T := AP.allLine s q b
  have hd := AP.prime_tail_on hs (show T ⊆ range (s+1) from filter_subset _ _)
  rw [kernel,Complex.ofReal_sum,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => prime_cost hz n).trans ?_)
  rw [sum_sub_distrib]
  exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans hd)
lemma log_budget (hs : 1 ≤ (s:ℝ)) (hq : 1 ≤ (q:ℝ)) :
    √s*(log (2*q*s))^2 ≤ 100*(q:ℝ)^2*(s:ℝ)^(3/4:ℝ) := by
  have ht : 1 ≤ (s:ℝ)^(1/8:ℝ) := Real.one_le_rpow hs (by norm_num)
  have hp : 0 < (s:ℝ) := by linarith
  have hq' : 0 < (q:ℝ) := by linarith
  have hn : 1 ≤ 2*(q:ℝ)*s := one_le_mul_of_one_le_of_one_le (by linarith) hs
  have hl : log (2*q*s) ≤ 10*(q:ℝ)*s^(1/8:ℝ) := by
    rw [Real.log_mul (by positivity) hp.ne',Real.log_mul (by norm_num) hq'.ne']
    linarith only [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hq',
      Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/8),
      mul_le_mul_of_nonneg_left ht hq'.le,mul_le_mul_of_nonneg_right hq (by positivity :
      0 ≤ (s:ℝ)^(1/8:ℝ))]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hn) hl 2)
    (Real.sqrt_nonneg (s:ℝ))).trans_eq ?_
  rw [Real.sqrt_eq_rpow,mul_pow,← Real.rpow_mul_natCast hp.le,
    show (3:ℝ)/4 = 1/2+(1/8)*↑(2:ℕ) by norm_num,Real.rpow_add hp]
  ring
lemma kernel_large (hC : 0 < C) (hs : 16 ≤ s) (hq : 0 < q) (hb : b.Coprime q)
    (hz : ‖z‖ = 1)
    (h : |(∑ n ∈ AP.allLine s q b, mark n) - AP.primary q b s| ≤
      C*√s*(log (2*q*s))^2) :
    ‖kernel z s q b - z*((s:ℝ)/q.totient:ℝ)‖ ≤
      ((2+C)*100)*(q:ℝ)^2*(s:ℝ)^(3/4:ℝ) := by
  have hr : 1 ≤ (s:ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hu : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have he := prime_adjust hz hs q b
  rw [AP.primary,AP.density,ite_eq_left hb,← div_eq_mul_inv] at h
  have hl : log s^2 ≤ (log (2*q*s))^2 := by
    apply pow_le_pow_left₀ (Real.log_nonneg hr) _ 2
    apply Real.log_le_log (by linarith)
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he (d:=C*√s*(log (2*q*s))^2) ?_).trans ?_)
  · rw [← mul_sub,norm_mul,hz,one_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h
  calc
    _ ≤ (2+C)*(√s*(log (2*q*s))^2) := by
      linarith only [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg s)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (log_budget hr hu)
      (by positivity : 0 ≤ 2+C)).trans_eq (by ring)
lemma kernel_small (hs : s < 16) (hq : 0 < q) (hz : ‖z‖ = 1) (b : ℕ) :
    ‖kernel z s q b - z*((s:ℝ)/q.totient:ℝ)‖ ≤ 300 := by
  have ht : (s:ℝ) ≤ 16 := by exact_mod_cast hs.le
  have h₁ : 1 ≤ (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  refine (norm_sub_le _ _).trans (le_trans (add_le_add (d:=(16:ℝ))
    ((norm_sum_le _ _).trans (sum_le_card_nsmul _ _ (16:ℝ) ?_)) ?_) ?_)
  · intro n hn
    have hn' : (n:ℝ) ≤ s := Nat.cast_le.mpr (Nat.lt_succ_iff.mp
      (mem_range.mp (mem_filter.mp hn).1))
    rw [norm_mul,one hz,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt_le_log.trans ((Real.log_le_self (Nat.cast_nonneg n)).trans (hn'.trans ht))
  · rw [norm_mul,hz,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_self (Nat.cast_nonneg s) h₁).trans ht
  rw [nsmul_eq_mul]
  have hv := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card
    (show AP.allLine s q b ⊆ range (s+1) from filter_subset _ _))
  rw [card_range,Nat.cast_add,Nat.cast_one] at hv
  linarith only [ht,hv]
theorem kernel_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : ℂ, ‖z‖ = 1 →
    ∀ q b : ℕ, 0 < q → b < q → b.Coprime q → ∀ x : ℝ, 1 ≤ x →
      ‖kernel z ⌊x⌋₊ q b - z*((x/q.totient):ℝ)‖ ≤ C*(q:ℝ)^2*x^(3/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := AP.raw
  refine ⟨(2+C)*100+301,by linarith,?_⟩
  intro z hz q b hq hb hc x hx
  have hr : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hu : 1 ≤ (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hv := Nat.floor_le (zero_le_one.trans hx)
  have hw : 1 ≤ (q:ℝ)^2*x^(3/4:ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) (Real.one_le_rpow hx (by norm_num))
  have ht : ‖kernel z ⌊x⌋₊ q b - z*((⌊x⌋₊:ℝ)/q.totient:ℝ)‖ ≤
      ((2+C)*100+300)*(q:ℝ)^2*x^(3/4:ℝ) := by
    rcases lt_or_ge ⌊x⌋₊ 16 with h'|h'
    · refine (kernel_small h' hq hz b).trans ?_
      rw [mul_assoc]
      exact (show (300:ℝ) ≤ (2+C)*100+300 by linarith).trans (le_mul_of_one_le_right (by positivity) hw)
    refine (kernel_large hC h' hq hc hz (h _ _ _ h' hq hb hc)).trans ?_
    have : 0 ≤ x := by linarith
    gcongr
    norm_num
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ht (d:=1) ?_).trans ?_)
  · rw [← mul_sub,norm_mul,hz,one_mul,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,← sub_div,abs_div,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv),abs_of_nonneg (Nat.cast_nonneg q.totient)]
    exact (div_le_self (sub_nonneg.mpr hv) hu).trans (by linarith [Nat.lt_floor_add_one x])
  linarith only [hw]
end GLPrime.Law.Mean
end
end

-- Typical.Root
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
lemma fourth (hx : 0 ≤ x) : (x^(1/4:ℝ))^4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num
lemma third (hx : 0 ≤ x) : x^(3/4:ℝ) = (x^(1/4:ℝ))^3 := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num
lemma quartic_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b^4 - a^4 ≤ 4 * (b-a) * b^3 := by
  have hb := ha.trans hab
  calc
    b^4 - a^4 = (b^3+a*b^2+a^2*b+a^3)*(b-a) := by ring
    _ ≤ (b^3+b*b^2+b^2*b+b^3)*(b-a) := by gcongr
    _ = _ := by ring
lemma step_inv (hn : 0 < n) :
    ((n:ℝ)^(3/4:ℝ))⁻¹ ≤ 4*((n:ℝ)^(1/4:ℝ) - ((n-1:ℕ):ℝ)^(1/4:ℝ)) := by
  have hh := Nat.cast_nonneg (α:=ℝ) n
  have ht := Nat.cast_nonneg (α:=ℝ) (n-1)
  rw [inv_le_iff_one_le_mul₀ (by positivity),third hh]
  have he := quartic_step (Real.rpow_nonneg ht (1/4:ℝ))
    (Real.rpow_le_rpow ht (Nat.cast_le.mpr (Nat.sub_le n 1)) (by norm_num))
  rw [fourth hh,fourth ht,Nat.cast_sub hn,Nat.cast_one] at he
  rw [Nat.cast_sub hn,Nat.cast_one]
  linarith only [he]
lemma inv_sum (n : ℕ) : (∑ m ∈ Ioc 0 n, ((m:ℝ)^(3/4:ℝ))⁻¹) ≤ 4*(n:ℝ)^(1/4:ℝ) := by
  induction n with
  | zero => rw [Ioc_eq_empty_of_le le_rfl,sum_empty]; positivity
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n)]
    have he := step_inv (Nat.succ_pos n)
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel] at he
    linarith
lemma root_sum (hx : 0 < x) :
    (∑ m ∈ seq x, (x/m)^(3/4:ℝ)) ≤ 4*x := by
  simp_rw [Real.div_rpow hx.le (Nat.cast_nonneg _),div_eq_mul_inv,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (inv_sum ⌊x⌋₊) (by positivity :
    0 ≤ x^(3/4:ℝ))).trans ?_
  calc
    _ ≤ x^(3/4:ℝ) * (4*x^(1/4:ℝ)) := by
      gcongr; exact Nat.floor_le hx.le
    _ = _ := by rw [mul_left_comm,← Real.rpow_add hx]; norm_num
lemma log_sum (hx : 0 < x) :
    (∑ n ∈ seq x, |log x - log n|) ≤ 8*x := by
  refine le_trans (b:=∑ n ∈ seq x, 2*(x/n)^(3/4:ℝ)) (sum_le_sum fun n hn => ?_) ?_
  · obtain ⟨hn,h⟩ := (mem_seq hx.le).mp hn
    have hp : 0 < (n:ℝ) := by positivity
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp h)),← Real.log_div hx.ne' hp.ne']
    have he := Real.log_le_rpow_div (by positivity : 0 ≤ x/n) (by norm_num : (0:ℝ)<3/4)
    linarith only [he,Real.rpow_nonneg (by positivity : 0 ≤ x/n) (3/4:ℝ)]
  rw [← mul_sum]
  linarith only [root_sum hx]
end GLPrime.Law.Mean
end
end

-- Typical.Hyperbola
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
def fiber (z : ℂ) (x : ℝ) (q b m : ℕ) :=
  ∑ n ∈ seq (x/m), if m*n ≡ b [MOD q] then multiplicity z n * (Λ n:ℂ) else 0
def row (x : ℝ) (q b : ℕ) := (seq x).filter fun n => n ≡ b [MOD q]
def logsum (z : ℂ) (x : ℝ) (q b : ℕ) :=
  ∑ n ∈ row x q b, multiplicity z n * (Real.log n:ℂ)
lemma reduce_iff (hb : b < q) : m ≡ b [MOD q] ↔ m % q = b := by
  rw [Nat.ModEq,Nat.mod_eq_of_lt hb]
lemma coprime_of_eq (h : m ≡ b [MOD q]) (hb : b.Coprime q) : m.Coprime q :=
  h.gcd_eq.trans hb
lemma reduced (hq : 0 < q) (hc : b.Coprime q) (hm : m.Coprime q) :
    ∃ a < q, a.Coprime q ∧ ∀ n : ℕ, m*n ≡ b [MOD q] ↔ n % q = a := by
  obtain ⟨u,hu⟩ : ∃ u : ℕ, m*u ≡ 1 [MOD q] := by
    rcases eq_or_lt_of_le (show 1 ≤ q from hq) with he|he
    · subst q; exact ⟨1,by simp [Nat.ModEq,Nat.mod_one]⟩
    obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hm he
    exact ⟨u,(reduce_iff he).mpr hu⟩
  let a := (u*b) % q
  have ha : a < q := Nat.mod_lt _ hq
  have he : a ≡ u*b [MOD q] := Nat.mod_mod _ _
  have hr : m*a ≡ b [MOD q] := (he.mul_left m).trans (by
    rw [← mul_assoc]
    simpa only [one_mul] using hu.mul_right b)
  refine ⟨a,ha,(Nat.coprime_mul_iff_left.mp (coprime_of_eq hr hc)).2,fun n => ?_⟩
  rw [← reduce_iff ha]
  exact ⟨fun h => (h.trans hr.symm).cancel_left_of_coprime hm.symm,
    fun h => (h.mul_left m).trans hr⟩
lemma zero_fiber (hc : b.Coprime q) (hm : ¬ m.Coprime q) (z : ℂ) (x : ℝ) :
    fiber z x q b m = 0 := by
  refine sum_eq_zero fun n _ => ite_eq_right ?_
  exact fun h => hm (Nat.coprime_mul_iff_left.mp (coprime_of_eq h hc)).1
lemma fiber_eq (hq : 0 < q) (hc : b.Coprime q) (hm : m.Coprime q) (z : ℂ) (x : ℝ) :
    ∃ a < q, a.Coprime q ∧ fiber z x q b m = kernel z ⌊x/m⌋₊ q a := by
  obtain ⟨a,ha,hu,hr⟩ := reduced hq hc hm
  refine ⟨a,ha,hu,?_⟩
  simp only [kernel,AP.allLine,AP.line,sum_filter,fiber,hr,seq]
  apply sum_subset
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2)
  intro n hn ht
  have : n = 0 := by simp only [mem_range,mem_Ioc] at hn ht; omega
  simp [this]
lemma nested (s : ℕ) (hm : 0 < m) (f : ℕ → ℂ) :
    (∑ n ∈ Ioc 0 s, if m*n ≤ s then f n else 0) = ∑ n ∈ Ioc 0 (s/m), f n := by
  rw [← sum_filter]
  apply sum_congr _ fun _ _ => rfl
  ext n
  rw [mem_filter,mem_Ioc,mem_Ioc,Nat.le_div_iff_mul_le hm,mul_comm n]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(Nat.le_mul_of_pos_left n hm).trans h.2⟩,h.2⟩⟩
lemma log_identity (z : ℂ) (x : ℝ) (q b : ℕ) :
    logsum z x q b = ∑ m ∈ seq x, multiplicity z m * fiber z x q b m := by
  let f (m n : ℕ) := multiplicity z m *
    (if m*n ≡ b [MOD q] then multiplicity z n * (Λ n:ℂ) else 0)
  rw [logsum,row,sum_filter,seq]
  refine Eq.trans ?_ ((OGP.Gain.conv_grid (H:=⌊x⌋₊) le_rfl f).trans ?_)
  · refine sum_congr rfl fun n hn => ?_
    rw [Nat.sum_divisorsAntidiagonal' f]
    have hn' := (mem_Ioc.mp hn).1
    rw [← ArithmeticFunction.vonMangoldt_sum,Complex.ofReal_sum,mul_sum,show (0:ℂ) = ∑ _ ∈ n.divisors, (0:ℂ) by simp,
      ← sum_ite_irrel]
    refine sum_congr rfl fun d hd => ?_
    have he := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
    have hp : 0 < n/d*d := he.symm ▸ hn'
    dsimp only [f]
    rw [mul_ite,mul_zero,← mul_assoc,← multiplicity_mul (Nat.pos_of_mul_pos_right hp)
      (Nat.pos_of_mul_pos_left hp),he]
  refine sum_congr rfl fun m hm => ?_
  rw [nested _ (mem_Ioc.mp hm).1 (f m),fiber,mul_sum,seq,Nat.floor_div_natCast]
end GLPrime.Law.Mean
end
end

-- Typical.Log
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
def F (z : ℂ) (x : ℝ) := ∑ n ∈ seq x, multiplicity z n
def A (z : ℂ) (x : ℝ) := ∑ n ∈ seq x, multiplicity z n / n
def Fq (z : ℂ) (x : ℝ) (q b : ℕ) := ∑ n ∈ row x q b, multiplicity z n
def Aq (z : ℂ) (x : ℝ) (q : ℕ) :=
  ∑ n ∈ (seq x).filter (fun n => n.Coprime q), multiplicity z n / n
def LawQ (C : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ q b : ℕ, 0 < q → b.Coprime q →
    ∀ x : ℝ, 1 ≤ x →
    ‖(log x:ℂ)*Fq z x q b - z*x/q.totient*Aq z x q‖ ≤ C*(q:ℝ)^2*x
def Law1 (C : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → ∀ x : ℝ, 1 ≤ x →
    ‖(log x:ℂ)*F z x - z*x*A z x‖ ≤ C*x
lemma trivial_F (hz : ‖z‖ = 1) (hx : 0 ≤ x) : ‖F z x‖ ≤ x := by
  refine (norm_sum_le _ _).trans ?_
  simpa [one hz] using (show (∑ n ∈ seq x, (1:ℝ)) ≤ x by simpa using size hx)
lemma log_adjust (hz : ‖z‖ = 1) (hx : 0 < x) (q b : ℕ) :
    ‖(log x:ℂ)*Fq z x q b - logsum z x q b‖ ≤ 8*x := by
  rw [Fq,logsum,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun n : ℕ => |log x-log n|)
    fun n _ => ?_).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      abs_nonneg _).trans (log_sum hx)))
  rw [mul_comm,← mul_sub,norm_mul,one hz,one_mul,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
lemma dot (z : ℂ) (x : ℝ) (q : ℕ) :
    z*x/q.totient*Aq z x q =
      ∑ m ∈ seq x, multiplicity z m *
        (if m.Coprime q then z*((x/m/q.totient):ℝ) else 0) := by
  rw [Aq,mul_sum,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_ite,mul_zero]
  split
  · push_cast; ring
  rfl
theorem log_law : ∃ C : ℝ, 1 ≤ C ∧ LawQ C := by
  obtain ⟨C,hC,h⟩ := kernel_bound
  have hC' := zero_lt_one.trans_le hC
  refine ⟨8+4*C,by linarith,?_⟩
  intro z hz q b hq hb x hx
  have hx' := zero_lt_one.trans_le hx
  have hu : 1 ≤ (q:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hq)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (log_adjust hz hx' q b)
    (d:=C*(q:ℝ)^2*(4*x)) ?_).trans ?_)
  · rw [log_identity,dot,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (g:=fun m : ℕ => C*(q:ℝ)^2*(x/m)^(3/4:ℝ)) fun m hm => ?_).trans ?_)
    · obtain ⟨hm,hmx⟩ := (mem_seq hx'.le).mp hm
      rw [← mul_sub,norm_mul,one hz,one_mul]
      split
      next hc =>
        obtain ⟨a,ha,hac,he⟩ := fiber_eq hq hb hc z x
        rw [he]
        exact h z hz q a hq ha hac _ ((one_le_div (by positivity)).mpr hmx)
      next hc =>
        rw [zero_fiber hb hc,sub_zero,norm_zero]; positivity
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (root_sum hx') (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hu hx'.le]
lemma LawQ.unrestricted (h : LawQ C) : Law1 C := by
  intro z hz x hx
  have he := h z hz 1 0 one_pos (by simp) x hx
  simpa [Fq,Aq,row,Nat.ModEq,Nat.mod_one,F,A] using he
end GLPrime.Law.Mean
end
end

-- Typical.Variation
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.Mean
variable {z : ℂ} {x y B C : ℝ} {s t q a b m n p d : ℕ}
def reciprocal (x : ℝ) := ∑ n ∈ seq x, (n:ℝ)⁻¹
def U (z : ℂ) (x : ℝ) := F z x / x
def D (z : ℂ) (x : ℝ) := (A z x - U z x) / (log x:ℂ)
lemma reciprocal_nat (n : ℕ) : reciprocal (n:ℝ) = (harmonic n:ℝ) := by
  rw [reciprocal,seq_nat,show Ioc 0 n = Icc 1 n by ext i; simp; omega]
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
lemma reciprocal_bounds (hx : 1 ≤ x) : log x ≤ reciprocal x ∧ reciprocal x ≤ log x+1 := by
  have he : reciprocal x = (harmonic ⌊x⌋₊:ℝ) := by
    rw [← reciprocal_nat,reciprocal,reciprocal,seq_nat];rfl
  rw [he]
  have h : 0 < ⌊x⌋₊ := Nat.le_floor (by simpa using hx : (↑(1:ℕ):ℝ) ≤ x)
  have hx' := zero_lt_one.trans_le hx
  refine ⟨(Real.log_le_log hx' ?_).trans (log_add_one_le_harmonic _),
    (harmonic_le_one_add_log _).trans ?_⟩
  · push_cast;exact (Nat.lt_floor_add_one x).le
  rw [add_comm]
  exact add_le_add_left (Real.log_le_log (by positivity) (Nat.floor_le hx'.le)) _
lemma reciprocal_diff (hz : ‖z‖ = 1) (hy : 1 ≤ y) (hx : y ≤ x) :
    ‖A z x-A z y‖ ≤ 1+log x-log y := by
  have hs : seq y ⊆ seq x := Ioc_subset_Ioc_right (Nat.floor_mono hx)
  rw [A,A,← sum_sdiff_eq_sub hs]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div,one hz,Complex.norm_natCast,one_div, sum_sdiff_eq_sub hs]
  change reciprocal x - reciprocal y ≤ _
  linarith only [(reciprocal_bounds hy).1,(reciprocal_bounds (hy.trans hx)).2]
lemma norm_u (hz : ‖z‖ = 1) (hx : 0 < x) : ‖U z x‖ ≤ 1 := by
  rw [U,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le,div_le_iff₀ hx,one_mul]
  exact trivial_F hz hx.le
lemma norm_a (hz : ‖z‖ = 1) (hx : 1 ≤ x) : ‖A z x‖ ≤ log x + 1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_div,one hz,Complex.norm_natCast,one_div]
  exact (reciprocal_bounds hx).2
lemma norm_d (hz : ‖z‖ = 1) (hx : 1 ≤ x) (hl : 1 ≤ log x) : ‖D z x‖ ≤ 3 := by
  have hl' := zero_lt_one.trans_le hl
  rw [D,norm_div,Complex.norm_real,Real.norm_of_nonneg hl'.le,div_le_iff₀ hl']
  exact (norm_sub_le _ _).trans ((add_le_add (norm_a hz hx)
    (norm_u hz (zero_lt_one.trans_le hx))).trans (by linarith))
lemma Law1.diff (h : Law1 C) (hz : ‖z‖ = 1) (hx : 1 ≤ x) (hl : 0 < log x) :
    ‖U z x - z*D z x‖ ≤ (C+1)/log x := by
  have hp := zero_lt_one.trans_le hx
  have hd : (log x:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have hp' : (x:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : U z x - z*D z x =
      (((log x:ℂ)*F z x-z*x*A z x)/x+z*U z x)/(log x:ℂ) := by
    rw [D,U];field_simp;ring
  rw [he,norm_div,Complex.norm_real,Real.norm_of_nonneg hl.le]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hl.le
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_le_iff₀ hp]
    exact h z hz x hx
  rw [norm_mul,hz,one_mul]
  exact norm_u hz hp
lemma successor (z : ℂ) (hn : 0 < n) :
    A z ↑(n+1) - U z ↑(n+1) = A z n - U z n + U z n/↑(n+1) := by
  simp only [A,U,F,seq_nat,sum_Ioc_succ_top (Nat.zero_le n)]
  push_cast
  have : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring
lemma recurrence (z : ℂ) (hn : 0 < n) (hl : 0 < log n) :
    D z ↑(n+1) =
      D z n + ((1/((n:ℝ)+1)/log (n+1:ℝ):ℝ):ℂ)*U z n -
        (((log (n+1:ℝ)-log n)/log (n+1:ℝ):ℝ):ℂ)*D z n := by
  have ht := hl.trans_le (Real.log_le_log (by positivity) (by linarith : (n:ℝ) ≤ n+1))
  rw [D,successor z hn,D]
  have he : (log n:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have he' : (log (n+1:ℝ):ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Nat.cast_add,Nat.cast_one,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one]
  field_simp
  ring
end GLPrime.Law.Mean
end
end

end Ogp01AnglesTypicalProof
