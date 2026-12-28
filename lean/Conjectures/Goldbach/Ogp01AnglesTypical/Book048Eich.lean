import Conjectures.Goldbach.Ogp01AnglesTypical.Book031Quartic
import Conjectures.Goldbach.Ogp01AnglesTypical.Book033Rise
import Conjectures.Goldbach.Ogp01AnglesTypical.Book036Dual
import Conjectures.Goldbach.Ogp01AnglesTypical.Book047Eich
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Eich.Form
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {d ℓ : ℕ}
variable {H L : Subgroup GQ} {P₀ : ℕ} {a : ℕ → ℂ}
open OGP (Form wt)
lemma raise_all (hf : Form N k χ a) (l : k = w+2) :
    ∃ (ψ : DirichletCharacter ℂ (5*N))
      (f : NebentypusCuspForm (5*N) ((w:ℤ)+2) ψ), f.toCuspForm ≠ 0 ∧
        ∀ p : ℕ, 5*N < p → p.Prime → IsHeckeEigenformAtχ f p (a p) ∧ ψ p = χ p := by
  have := hf.level
  have : NeZero (5*N) := ⟨by omega⟩
  have m : N ∣ 5*N := dvd_mul_left _ _
  have u : (w:ℤ)+2 = (k:ℤ) := by omega
  rw [u]
  refine ⟨DirichletCharacter.changeLevel m χ,restrictNebentypusCuspForm m hf.neb,?_,?_⟩
  · apply OGP.Form.nonzero
    rw [coeffχ_restrictNebentypusCuspForm,hf.coeff,hf.one]
  intro p hs hp
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hs)
  refine ⟨isHeckeEigenformAtχ_restrict m hf.neb p (a p) hc (hf.eigen hp),?_⟩
  have he := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ m
    (Nat.isCoprime_iff_coprime.mpr hc)
  exact_mod_cast he
theorem form_quotient (hf : Form N k χ a) (hk : Odd k)
    (hc : IsComplexConj c) (hH : Cubic H c)
    (hs : ∀ p : ℕ, P₀ ≤ p → ∀ [Fact p.Prime] (g : GQ), Arithmetic p g → g ∉ H → wt k a p = 1) :
    ∃ (L : Subgroup GQ) (P' : ℕ), QuotientData H c L ∧
      Entries H L P' a (fun p => χ p * (p:ℂ)^(k-1)) := by
  have := hf.weight
  have := hf.level
  let w := k-2
  have h₀ : 5 ≤ 5*N := by omega
  have : NeZero (5*N) := ⟨by omega⟩
  have hw : Odd w := by obtain ⟨t,ht⟩ := hk;exact ⟨t-1,by unfold w;omega⟩
  obtain ⟨ψ,f,hf',hg⟩ := raise_all hf (w:=w) (by unfold w;omega)
  have he : w+1 = k-1 := by unfold w;omega
  let b := max (5*N+1) P₀
  have ha (p : ℕ) (hp : b ≤ p) (hp' : p.Prime) : IsHeckeEigenformAtχ f p (a p) :=
    (hg p (le_of_max_le_left hp) hp').1
  obtain ⟨L,P',hL,hg'⟩ := exact_quotient h₀ hw hf' ha hc hH (by
    intro p hp hp' g hr hu
    have ht : 5*N < p := le_of_max_le_left hp
    rw [he,(hg p ht hp'.out).2]
    exact Eisen.Coeff.eigen_square hf hp'.out
      (hp'.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hf.level (by omega)))
      (hs _ (le_of_max_le_right hp) _ hr hu))
  refine ⟨L,max P' (5*N+1),hL,?_⟩
  intro p hp hp' g hr
  have ht := hg' p (le_of_max_le_left hp) g hr
  simp only [he,(hg p (le_of_max_le_right hp) hp'.out).2] at ht
  exact ht
end GLPrime.Eich
end
end

-- Eich.Cubic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eich
open RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
open Polynomial CongruenceSubgroup
open scoped MatrixGroups Matrix
variable {M N w k p n : ℕ} {χ : DirichletCharacter ℂ N}
  {A B D : DM.SL} {U R T : Mat2} {x y : PVec N} {z : ℂ} {P Q : ℂ[X]}
  {F G : ℂ → ℂ} {f : NebentypusCuspForm N ((w:ℤ) + 2) χ}
open New GLPrime.PlaceTheory GLPrime.GalChar
variable {c g : GQ} {d ℓ : ℕ}
variable {H L : Subgroup GQ} {P₀ : ℕ} {a : ℕ → ℂ}
open OGP (Form wt)
variable {q : ℕ} [NeZero q] {ψ : DirichletCharacter ℂ q}
def galoisChar (ψ : DirichletCharacter ℂ q) : GQ →* ℂˣ := ψ.toUnitHom.comp (cycl q)
lemma galoisChar_apply (ψ : DirichletCharacter ℂ q) (g : GQ) :
    (galoisChar ψ g).val = ψ (cycl q g).val := MulChar.coe_toUnitHom _ _
lemma galoisChar_cube (h : ψ^3 = 1) (g : GQ) : galoisChar ψ g ^ 3 = 1 := by
  apply Units.ext
  change ((galoisChar ψ g).val)^3 = 1
  rw [galoisChar_apply,← MulChar.pow_apply' _ (by decide : 3 ≠ 0),h,
    MulChar.one_apply (cycl _ _).isUnit]
lemma galoisChar_index (h : ψ^3 = 1) (hn : ψ ≠ 1) : (galoisChar ψ).ker.index = 3 := by
  have hr : (galoisChar ψ).range ≤ rootsOfUnity 3 ℂ := by
    rintro _ ⟨g,rfl⟩
    exact galoisChar_cube h g
  have hd := Subgroup.card_dvd_of_le hr
  rw [(Complex.isPrimitiveRoot_exp _ (by decide : 3 ≠ 0)).card_rootsOfUnity,← Subgroup.index_ker,
    Nat.dvd_prime (by decide : Nat.Prime 3)] at hd
  apply hd.resolve_left
  intro hh
  apply hn
  apply MulChar.ext
  intro u
  obtain ⟨g,hg⟩ := cyclotomicCharMod_surjective q u
  have hu : galoisChar ψ g = 1 := by
    change g ∈ (galoisChar ψ).ker
    rw [Subgroup.index_eq_one.mp hh]
    trivial
  change cycl q g = u at hg
  rw [MulChar.one_apply u.isUnit,← hg,← galoisChar_apply,hu,Units.val_one]
lemma cubic (h : ψ^3 = 1) (hn : ψ ≠ 1) (hc : IsComplexConj c) :
    Cubic (galoisChar ψ).ker c := by
  have hm : c^2 = 1 := by rw [sq,hc.mul_self (K:=ℚ)]
  refine ⟨inferInstance,?_,galoisChar_index h hn,hm,?_⟩
  · apply Subgroup.isOpen_of_mem_nhds _ (g:=1)
    filter_upwards [cycl_quiet q] with g hg
    change ψ.toUnitHom (cycl q g) = 1
    rw [hg,map_one]
  change galoisChar ψ c = 1
  have he := galoisChar_cube h c
  rwa [show (3:ℕ) = 2+1 from rfl,pow_succ,← map_pow,hm,map_one,one_mul] at he
end GLPrime.Eich
end
end

-- Lattice.Scatter
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Lattice
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (win)
variable {f g : ℕ → ℂ} {h i v l J : ℕ} {X x y t u ε δ C D K T : ℝ}
variable (m₀ : Datum)
def spread (d : ℕ) (f : ℕ → ℂ) (n : ℕ) := if d ∣ n then f (n/d) else 0
lemma spread_mul (hd : 0 < d) (f : ℕ → ℂ) (n : ℕ) :
    spread d f (d*n) = f n := by
  rw [spread,ite_eq_left (dvd_mul_right d _),Nat.mul_div_cancel_left _ hd]
lemma nat_inj (hd : 0 < d) : Function.Injective (fun n : ℕ => d*n) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
lemma spread_sum (hd : 0 < d) (hf : Summable f) : Summable (spread d f) := by
  refine ((nat_inj hd).hasSum_iff (f:=spread d f) (a:=∑' n, f n) ?_).mp ?_ |>.summable
  · intro n hn
    exact ite_eq_right (show ¬ d ∣ n from by rintro ⟨n,rfl⟩;exact hn ⟨n,rfl⟩)
  simpa only [Function.comp_def,spread_mul hd] using hf.hasSum
def fiber (j d a : ℕ) := (range j).filter (fun b => (d*b) % j = a)
lemma fiber_size (hj : 0 < j) (hd : 0 < d) (a : ℕ) : (fiber j d a).card ≤ d := by
  conv_rhs => rw [← card_range d]
  refine card_le_card_of_injOn (fun b => d*b/j) ?_ ?_
  · intro b hb
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hj).mpr
      (Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hb).1) hd))
  intro b hb c hc he
  change d*b/j = d*c/j at he
  have h : d*b % j = d*c % j := (mem_filter.mp hb).2.trans (mem_filter.mp hc).2.symm
  apply Nat.eq_of_mul_eq_mul_left hd
  calc d*b = d*b % j + j * (d*b/j) := (Nat.mod_add_div _ _).symm
       _ = d*c := by rw [h,he,Nat.mod_add_div]
lemma spread_residue (hj : 0 < j) (hd : 0 < d) (hf : Summable f) (a : ℕ) :
    residue j a (spread d f) = ∑ b ∈ fiber j d a, residue j b f := by
  unfold residue
  rw [← Summable.tsum_finsetSum (f:=fun b => restrict j b f) (fun b _ => restrict_sum j b hf)]
  rw [← (nat_inj hd).tsum_eq (f:=restrict j a (spread d f)) (fun n hn => by
    by_contra hv
    have hn' : ¬ d ∣ n := by rintro ⟨k,rfl⟩;exact hv ⟨k,rfl⟩
    exact hn (by simp [restrict,spread,hn']))]
  apply tsum_congr
  intro n
  have h : n % j ∈ fiber j d a ↔ d*n % j = a := by
    rw [fiber,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ hj),Nat.mul_mod_mod]
  simp only [restrict,spread_mul hd,Finset.sum_ite_eq,h]
lemma fiber_sum (hj : 0 < j) (d : ℕ) (F : ℕ → ℝ) :
    ∑ a ∈ range j, ∑ b ∈ fiber j d a, F b = ∑ b ∈ range j, F b := by
  simp_rw [fiber,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by rw [Finset.sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.mod_lt _ hj))]
lemma spread_squares (hj : 0 < j) (hd : 0 < d) (hf : Summable f) :
    squares j (spread d f) ≤ d * squares j f := by
  rw [squares,squares,← fiber_sum hj d (fun b => ‖residue j b f‖^2),Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [spread_residue hj hd hf]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_size hj hd a)
        (sum_nonneg fun _ _ => sq_nonneg _)))
lemma scalar_squares (j : ℕ) (z : ℂ) (f : ℕ → ℂ) :
    squares j (fun n => z * f n) = ‖z‖^2 * squares j f := by
  have h (a : ℕ) : residue j a (fun n => z * f n) = z * residue j a f := by
    rw [residue,residue,← tsum_mul_left]
    simp only [restrict,mul_ite,mul_zero]
  simp_rw [squares,h,norm_mul,mul_pow,Finset.mul_sum]
end GLPrime.Eisen.Quartic.Lattice
end
end

-- Lattice.Waves
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Lattice
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (win)
variable {f g : ℕ → ℂ} {h i v l J : ℕ} {X x y t u ε δ C D K T : ℝ}
variable (m₀ : Datum)
def pulse (f : ℕ → ℂ) (x t : ℝ) (n : ℕ) :=
  f n * sample (fun _ => 1) x t n
def Sound (f : ℕ → ℂ) := f 0 = 0 ∧ ∀ x t, Summable (pulse f x t)
lemma orig_sound : Sound (coeff m₀) := ⟨ArithmeticFunction.map_zero,direct_sum m₀⟩
lemma pulse_spread (hd : 0 < d) (h₀ : f 0 = 0) (x t : ℝ) :
    pulse (spread d f) x t =
      fun n => raw d * spread d (pulse f (x-Real.log d) t) n := by
  ext1 n
  by_cases he : d ∣ n
  · obtain ⟨m,rfl⟩ := he
    by_cases hm : m = 0
    · simp [pulse,spread,hm,h₀]
    rw [pulse,spread_mul hd,sample_mul hd (Nat.pos_of_ne_zero hm),spread_mul hd,pulse,mul_left_comm]
  simp [pulse,spread,he]
lemma Sound.spread (hf : Sound f) (hd : 0 < d) : Sound (Lattice.spread d f) := by
  refine ⟨by simp [Lattice.spread,hf.1],fun x t => ?_⟩
  rw [pulse_spread hd hf.1]
  exact (spread_sum hd (hf.2 _ _)).mul_left _
lemma norm_raw_sq (hd : 0 < d) : ‖raw d‖^2 = (d:ℝ)⁻¹ := by
  rw [norm_raw hd,← Real.rpow_mul_natCast (Nat.cast_nonneg _),
    show -(1/2:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one]
lemma pulse_bound (hj : 0 < j) (hf : Sound f) (hd : 0 < d) (x t : ℝ) :
    squares j (pulse (spread d f) x t) ≤ squares j (pulse f (x-Real.log d) t) := by
  rw [pulse_spread hd hf.1,scalar_squares,norm_raw_sq hd]
  exact (mul_le_mul_of_nonneg_left (spread_squares hj hd (hf.2 _ _))
    (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans_eq (inv_mul_cancel_left₀ (by positivity) _)
lemma pulse_cont (hj : 0 < j) (hf : Sound f) (x : ℝ) :
    Continuous fun t => squares j (pulse f x t) := by
  have hr (a : ℕ) : Continuous fun t => residue j a (pulse f x t) := by
    refine continuous_tsum (f:=fun n t => restrict j a (pulse f x t) n)
      ?_ (hf.2 x 0).norm ?_
    · intro n
      by_cases h : n % j = a
      · simp only [restrict,h,ite_true,pulse,sample_one]
        exact continuous_const.mul
          (continuous_const.mul (continuous_const.mul (wave_cont _)))
      simp only [restrict,h,ite_false]
      exact continuous_const
    intro n t
    exact (restrict_bound _ _ _ _).trans_eq (by simp only [pulse,sample_one,norm_mul,wave_norm])
  exact continuous_finsetSum _ fun a _ => (hr a).norm.pow 2
def energy (f : ℕ → ℂ) (j : ℕ) (x T : ℝ) :=
  ∫ t in win T, squares j (pulse f x t)
lemma energy_spread (hj : 0 < j) (hf : Sound f) (hd : 0 < d) (x T : ℝ) :
    energy (spread d f) j x T ≤ energy f j (x-Real.log d) T :=
  integral_mono (pulse_cont hj (hf.spread hd) x).integrableOn_Icc
    (pulse_cont hj hf _).integrableOn_Icc (pulse_bound hj hf hd x)
end GLPrime.Eisen.Quartic.Lattice
end
end

-- Lattice.Linear
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Lattice
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (win)
variable {f g : ℕ → ℂ} {h i v l J : ℕ} {X x y t u ε δ C D K T : ℝ}
variable (m₀ : Datum)
variable {ι : Type*} {S : Finset ι} {c : ι → ℂ} {F : ι → ℕ → ℂ}
def linear (S : Finset ι) (c : ι → ℂ) (F : ι → ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ S, c i * F i n
lemma linear_sum (h : ∀ i ∈ S, Summable (F i)) :
    Summable (linear S c F) :=
  summable_sum (fun i hi => (h i hi).mul_left (c i))
lemma linear_residue (h : ∀ i ∈ S, Summable (F i)) (j a : ℕ) :
    residue j a (linear S c F) = ∑ i ∈ S, c i * residue j a (F i) := by
  have he : restrict j a (linear S c F) =
      linear S c (fun i => restrict j a (F i)) := by
    ext1 n
    by_cases hn : n % j = a <;> simp [restrict,hn,linear]
  rw [residue,he]
  unfold linear
  rw [Summable.tsum_finsetSum (f:=fun i n => c i * restrict j a (F i) n)
     (fun i hi => (restrict_sum j a (h i hi)).mul_left _)]
  simp only [tsum_mul_left,residue]
lemma linear_squares (h : ∀ i ∈ S, Summable (F i)) (j : ℕ) :
    squares j (linear S c F) ≤ (S.card:ℝ) * ∑ i ∈ S, ‖c i‖^2 * squares j (F i) := by
  simp only [squares,linear_residue h,Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp_rw [← Finset.mul_sum,← mul_pow,← norm_mul]
  exact sq_sum_le_card_mul_sum_sq
lemma pulse_linear (S : Finset ι) (c : ι → ℂ) (F : ι → ℕ → ℂ) (x t : ℝ) :
    pulse (linear S c F) x t = linear S c (fun i => pulse (F i) x t) := by
  ext1 n
  simp only [pulse,linear,sum_mul,mul_assoc]
lemma linear_sound (h : ∀ i ∈ S, Sound (F i)) : Sound (linear S c F) := by
  refine ⟨sum_eq_zero fun i hi => by rw [(h i hi).1,mul_zero],fun x t => ?_⟩
  rw [pulse_linear]
  exact linear_sum fun i hi => (h i hi).2 _ _
lemma energy_linear (hj : 0 < j) (h : ∀ i ∈ S, Sound (F i)) (x T : ℝ) :
    energy (linear S c F) j x T ≤ (S.card:ℝ) * ∑ i ∈ S, ‖c i‖^2 * energy (F i) j x T := by
  have hi (i : ι) (hi : i ∈ S) : IntegrableOn
      (fun t => ‖c i‖^2 * squares j (pulse (F i) x t)) (win T) :=
    ((pulse_cont hj (h i hi) x).integrableOn_Icc).const_mul _
  have hl : IntegrableOn (fun t => squares j (pulse (linear S c F) x t)) (win T) :=
    (pulse_cont hj (linear_sound (c:=c) h) x).integrableOn_Icc
  apply (integral_mono hl ((integrable_finsetSum _ hi).const_mul (S.card:ℝ)) ?_).trans_eq
  · rw [integral_const_mul,integral_finsetSum _ hi]
    simp only [integral_const_mul,energy]
  intro t
  dsimp only
  rw [pulse_linear]
  exact linear_squares (fun i hi => (h i hi).2 _ _) _
end GLPrime.Eisen.Quartic.Lattice
end
end

-- Lattice.Credit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Lattice
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (win)
variable {f g : ℕ → ℂ} {h i v l J : ℕ} {X x y t u ε δ C D K T : ℝ}
variable (m₀ : Datum)
def scale (ε x T : ℝ) (J : ℕ) :=
  Real.exp (ε/40*x)*(1+T)^(2+ε)*(J:ℝ)^(1+ε)
structure Credit (f : ℕ → ℂ) (ε C : ℝ) : Prop where
  sound : Sound f
  pos : 0 < C
  rate : 0 < ε
  mean : ∀ J : ℕ, ∀ T x : ℝ, 1 ≤ J → 0 < T →
    ∑ j ∈ Icc 1 J, energy f j x T ≤ C * scale ε x T J
theorem original (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ C : ℝ, Credit (coeff m₀) ε C := by
  obtain ⟨C,hC,h⟩ := class_mean m₀ (by positivity : 0 < ε/80) (by linarith)
  refine ⟨C,orig_sound m₀,hC,hε,fun J T x hJ hT => (h J T x hJ hT).trans ?_⟩
  have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have ht : 1 ≤ 1+T := by linarith
  rw [scale,← mul_assoc,← mul_assoc,show 2*(ε/80) = ε/40 by ring]
  gcongr <;> linarith
theorem Credit.spread (hc : Credit f ε C) (hd : 0 < d) : Credit (spread d f) ε C := by
  refine ⟨hc.sound.spread hd,hc.pos,hc.rate,fun J T x hJ hT => ?_⟩
  refine (sum_le_sum (s:=Icc 1 J) (fun j hj =>
    energy_spread (mem_Icc.mp hj).1 hc.sound hd x T)).trans
    ((hc.mean J T _ hJ hT).trans ?_)
  have := hc.pos
  have := hc.rate
  unfold scale
  gcongr
  exact sub_le_self _ (Real.log_nonneg (by exact_mod_cast hd))
theorem Credit.linear {ι : Type*} {S : Finset ι} {c : ι → ℂ} {F : ι → ℕ → ℂ}
    (hε : 0 < ε) (hC : 0 < C) (hK : 0 < K)
    (hc : ∀ i ∈ S, Credit (F i) ε C)
    (hs : (S.card:ℝ) ≤ K) (hb : ∀ i ∈ S, ‖c i‖ ≤ K^5) :
    Credit (linear S c F) ε (K^12 * C) := by
  have h i hi := (hc i hi).sound
  refine ⟨linear_sound h,by positivity,hε,fun J T x hJ hT => ?_⟩
  have hn : 0 ≤ scale ε x T J := by unfold scale; positivity
  refine (sum_le_sum (s:=Icc 1 J) (fun j hj =>
    energy_linear (c:=c) (mem_Icc.mp hj).1 h x T)).trans ?_
  rw [← Finset.mul_sum,sum_comm]
  have hl : ∀ i ∈ S, (∑ j ∈ Icc 1 J, ‖c i‖^2 * energy (F i) j x T) ≤
      (K^5)^2 * (C * scale ε x T J) := by
    intro i hi
    rw [← Finset.mul_sum]
    apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hb i hi) 2)
      ((hc i hi).mean J T x hJ hT) _ (sq_nonneg _)
    exact sum_nonneg fun _ _ => integral_nonneg fun _ => squares_nn _ _
  refine (mul_le_mul hs (Finset.sum_le_sum hl) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => squares_nn _ _))
    hK.le).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity))
    hK.le).trans_eq ?_
  ring
end GLPrime.Eisen.Quartic.Lattice
end
end

-- Lattice.Packed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Lattice
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Hybrid (win)
variable {f g : ℕ → ℂ} {h i v l J : ℕ} {X x y t u ε δ C D K T : ℝ}
variable (m₀ : Datum)
lemma finite_expansion (hh : 0 < h) (hr : 0 < r) :
    ⇑(subseq m₀ h r) = linear (support h r) (remove m₀ h r)
      (fun i => spread i (coeff m₀)) := by
  ext1 n
  rw [subseq_finite m₀ (Nat.mul_pos hh hr).ne',linear]
  simp only [spread,mul_ite,mul_zero]
lemma controls_subseq (hc : Credit (coeff m₀) ε C)
    (hh : 0 < h) (hr : 0 < r) (hp : Price ((h:ℝ)*r) δ K) :
    Credit (subseq m₀ h r) ε (K^12 * C) := by
  rw [finite_expansion m₀ hh hr]
  refine Credit.linear hc.rate hc.pos (zero_lt_one.trans_le hp.one)
    (fun i hi => hc.spread (Nat.pos_of_mem_divisors hi)) (hp.support_card le_rfl)
    (fun i hi => ?_)
  exact (remove_bound m₀ h r i).trans
    (pow_le_pow_left₀ (tauD_nn _) (hp.support_weight hh hr le_rfl hi).1 _)
theorem packed (hε : 0 < ε) (he : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h r l : ℕ}, 0 < h → 0 < r → 0 < l →
      Credit (spread l (subseq m₀ h r)) ε (C * ((h:ℝ)*r)^ε) := by
  obtain ⟨A,ha⟩ := original m₀ hε he
  obtain ⟨D,hD,hd⟩ := uniform_price (by positivity : 0 < ε/60)
  have := ha.pos
  have := zero_lt_one.trans_le hD
  refine ⟨D^12*A,by positivity,fun {h r l} hh hr hl => ?_⟩
  have hp := hd ((h:ℝ)*r) (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hh) (by exact_mod_cast hr))
  have hw := (controls_subseq m₀ ha hh hr hp).spread hl
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (h:ℝ)*r),
    show 5*(ε/60)*(↑(12:ℕ):ℝ) = ε by push_cast;ring,mul_right_comm] at hw
  exact hw
structure Packet where
  seq : ℕ → ℂ
  sound : Sound seq
instance : CoeFun Packet fun _ => ℕ → ℂ := ⟨Packet.seq⟩
def marked (hh : 0 < h) (hr : 0 < r) (hl : 0 < l) : Packet :=
  ⟨spread l (subseq m₀ h r),by
    obtain ⟨C,_,hc⟩ := packed m₀ zero_lt_one le_rfl
    exact (hc hh hr hl).sound⟩
end GLPrime.Eisen.Quartic.Lattice
end
end

-- Vary.Meter
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
def timeWeight (ε x : ℝ) (j n : ℕ) :=
  Quartic.Lattice.energy m₀ j x (2^n)/(1+(2:ℝ)^n)^(2+2*ε)
def timeCap (ε C x : ℝ) (J : ℕ) :=
  C*Real.exp (ε/40*x)*(J:ℝ)^(1+ε)
lemma time_alloc (hε : 0 < ε) (hC : 0 < C) (hc : Credit m₀ ε C) :
    Allocation (timeWeight m₀ ε x) (timeCap ε C x) ε := by
  refine ⟨hε,fun j n => div_nonneg (integral_nonneg fun _ => squares_nn _ _)
    (by positivity),fun J _ => by unfold timeCap;positivity,fun J hJ n => ?_⟩
  unfold timeWeight
  rw [← Finset.sum_div]
  have h := div_le_div_of_nonneg_right (hc.mean J (2^n) x hJ (by positivity))
    (by positivity : 0 ≤ (1+(2:ℝ)^n)^(2+2*ε))
  rw [Quartic.Lattice.scale,← mul_assoc,← mul_assoc] at h
  refine h.trans ?_
  have hh := discount_le n hε (le_add_of_nonneg_left one_pos.le) 2
  unfold timeCap
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ C*Real.exp (ε/40*x)*(J:ℝ)^(1+ε)))
lemma squareMass_mono (hj : 1 ≤ j) (h : T ≤ Y) (x : ℝ) :
    Quartic.Lattice.energy m₀ j x T ≤ Quartic.Lattice.energy m₀ j x Y :=
  setIntegral_mono_set (Quartic.Lattice.pulse_cont hj m₀.sound x).integrableOn_Icc
    (.of_forall fun _ => squares_nn _ _) (.of_forall (Set.Icc_subset_Icc (neg_le_neg h) h))
lemma time_le (hε : 0 < ε) (hC : 0 < C) (hc : Credit m₀ ε C)
    (hj : 1 ≤ j) (hT : 0 < T) :
    Quartic.Lattice.energy m₀ j x T ≤
      pot (timeWeight m₀ ε x) j * (3:ℝ)^(2+2*ε) * (1+T)^(2+2*ε) := by
  have h := time_alloc (x:=x) m₀ hε hC hc
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near (by linarith : 1 ≤ 1+T) (by norm_num : (1:ℝ)<2)
  have ht : T ≤ (2:ℝ)^(n+1) := by linarith
  have he : 1+(2:ℝ)^(n+1) ≤ 3*(1+T) := by rw [pow_succ]; linarith
  refine (squareMass_mono m₀ hj ht x).trans ?_
  have hv := h.bound hj (n+1)
  rw [timeWeight,div_le_iff₀ (by positivity)] at hv
  rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  exact hv.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    he (by positivity)) (h.pot_nn _))
def modulusWeight (ε x : ℝ) (j n : ℕ) :=
  if j ≤ 2^n then pot (timeWeight m₀ ε x) j / ((2:ℝ)^n)^(1+2*ε) else 0
def modulusCap (ε C x : ℝ) (_ : ℕ) := C*Real.exp (ε/40*x)*fund ε
lemma modulus_alloc (hε : 0 < ε) (hC : 0 < C) (hc : Credit m₀ ε C) :
    Allocation (modulusWeight m₀ ε x) (modulusCap ε C x) ε := by
  have h := time_alloc (x:=x) m₀ hε hC hc
  have hv := fund_pos ε
  refine ⟨hε,?_,fun J _ => by unfold modulusCap;positivity,fun J hJ n => ?_⟩
  · intro j n
    unfold modulusWeight
    split_ifs
    · exact div_nonneg (h.pot_nn _) (by positivity)
    exact le_rfl
  unfold modulusWeight
  rw [← sum_filter,← Finset.sum_div]
  have hh : (Icc 1 J).filter (fun j => j ≤ 2^n) ⊆ Icc 1 (2^n) := by
    intro j hj
    obtain ⟨ha,hb⟩ := mem_filter.mp hj
    exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1,hb⟩
  have ht := (sum_le_sum_of_subset_of_nonneg hh (f:=pot (timeWeight m₀ ε x))
    (fun j _ _ => h.pot_nn j)).trans (h.total (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))))
  rw [timeCap,Nat.cast_pow,Nat.cast_ofNat] at ht
  refine (div_le_div_of_nonneg_right ht (by positivity)).trans ?_
  unfold modulusCap
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (discount_le n hε le_rfl 1)
      (by positivity : 0 ≤ C*Real.exp (ε/40*x)*fund ε))
lemma modulus_le (hε : 0 < ε) (hC : 0 < C) (hc : Credit m₀ ε C)
    (hj : 1 ≤ j) :
    pot (timeWeight m₀ ε x) j ≤ pot (modulusWeight m₀ ε x) j * (2:ℝ)^(1+2*ε) * (j:ℝ)^(1+2*ε) := by
  have h := modulus_alloc (x:=x) m₀ hε hC hc
  obtain ⟨n,hn,hu⟩ := exists_nat_pow_near (by exact_mod_cast hj : 1 ≤ (j:ℝ)) (by norm_num : (1:ℝ)<2)
  have ht : j ≤ 2^(n+1) := by exact_mod_cast hu.le
  have he : (2:ℝ)^(n+1) ≤ 2*j := by rw [pow_succ];linarith
  have hv := h.bound hj (n+1)
  rw [modulusWeight,ite_eq_left ht,div_le_iff₀ (by positivity)] at hv
  rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
  exact hv.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    he (by positivity)) (h.pot_nn _))
structure Costs (ε x : ℝ) (H : ℕ → ℝ) : Prop where
  nn : ∀ j : ℕ, 0 ≤ H j
  price : ∀ j : ℕ, 1 ≤ j → ∀ T : ℝ, 0 < T →
    Quartic.Lattice.energy m₀ j x T ≤ H j * (j:ℝ)^(1+2*ε)*(1+T)^(2+2*ε)
def Costed (ε C : ℝ) : Prop :=
  ∀ x : ℝ, ∃ H, Costs m₀ ε x H ∧
    ∀ J : ℕ, ∑ j ∈ Icc 1 J, H j ≤ C*Real.exp (ε/40*x)
def expense (ε D : ℝ) := ((2:ℝ)^(1+2*ε)*3^(2+2*ε))*D*fund ε*fund ε
lemma expense_pos {D : ℝ} (hD : 0 < D) (ε : ℝ) : 0 < expense ε D := by
  have := fund_pos ε
  unfold expense
  positivity
lemma costed {D : ℝ} (h : Credit m₀ ε D) : Costed m₀ ε (expense ε D) := by
  have hε := h.rate
  have hD := h.pos
  let K := (2:ℝ)^(1+2*ε)*3^(2+2*ε)
  have hK : 0 < K := by unfold K; positivity
  have ht := fund_pos ε
  intro x
  have hm := modulus_alloc (x:=x) m₀ hε hD h
  let H := fun j => K*pot (modulusWeight m₀ ε x) j
  refine ⟨H,⟨fun j => mul_nonneg hK.le (hm.pot_nn j),fun j hj T hT => ?_⟩,fun J => ?_⟩
  · refine (time_le m₀ hε hD h hj hT).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (modulus_le m₀ hε hD h hj) (by positivity))
      (by positivity)).trans_eq ?_
    unfold H K
    ring
  by_cases hj : J = 0
  · rw [hj,Icc_eq_empty_of_lt (by decide),sum_empty];unfold expense;positivity
  unfold H
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hm.total (Nat.pos_of_ne_zero hj)) hK.le).trans_eq ?_
  unfold modulusCap expense K
  ring
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Fourier
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable (h₀ : Mask)
def direct (x t : ℝ) := Quartic.Lattice.pulse m₀ x t
lemma direct_sum (x t : ℝ) : Summable (direct m₀ x t) := m₀.sound.2 x t
lemma direct_zero (x t : ℝ) : direct m₀ x t 0 = 0 := by
  rw [direct,Quartic.Lattice.pulse,m₀.sound.1,zero_mul]
def tinted (h : Mask) (x t : ℝ) := h.apply (direct m₀ x t)
lemma tinted_sum (h : Mask) (x t : ℝ) : Summable (tinted m₀ h x t) :=
  h.summable (direct_sum m₀ x t)
def constant (n : ℕ) := m₀ n * raw n * mass
theorem direct_eq (x t : ℝ) (n : ℕ) :
    direct m₀ x t n = constant m₀ n * phase (x-Real.log n) t := by
  rw [direct,Quartic.Lattice.pulse,sample_one,constant,phase,gauss,wave,exp_add,ofReal_exp]
  push_cast
  ring
theorem optical_product (p : ℕ × ℕ) (a r x t u : ℝ) :
    optical a r p * product (direct m₀ x t) (tinted m₁ h₀ x u) p =
      factor a t u r * product (direct m₀ (x+a) (t+r)) (tinted m₁ h₀ (x-a) (u+r)) p := by
  simp only [product,tinted,Mask.apply,direct_eq,map_mul,optical]
  have he := phase_pair (x-Real.log p.1) (x-Real.log p.2) a t u r
  rw [show x-Real.log p.2-(x-Real.log p.1) = sep p by unfold sep; ring,
    show x-Real.log p.1+a = x+a-Real.log p.1 by ring,
    show x-Real.log p.2-a = x-a-Real.log p.2 by ring] at he
  linear_combination conj (constant m₀ p.1) * constant m₁ p.2 * h₀ p.2 * he
theorem translate_norm (p : ℕ × ℕ) (a x t u : ℝ) :
    Real.exp (a*sep p) * ‖product (direct m₀ x t) (tinted m₁ h₀ x u) p‖ =
      Real.exp (a^2) * ‖product (direct m₀ (x+a) t) (tinted m₁ h₀ (x-a) u) p‖ := by
  simpa only [norm_mul,optical_norm,factor_norm,add_zero] using
    congrArg norm (optical_product m₀ m₁ h₀ p a 0 x t u)
def summand (j : ℕ) (T a x t u : ℝ) (p : ℕ × ℕ) (v : ℝ) :=
  if p.1 ≡ p.2 [MOD j] then mode T a p v * product (direct m₀ x t) (tinted m₁ h₀ x u) p else 0
def side (j : ℕ) (T a x t u : ℝ) (v : ℝ) :=
  spec (window T) v * factor a t u (rate T v) *
    corr j (direct m₀ (x+a) (t+rate T v)) (tinted m₁ h₀ (x-a) (u+rate T v))
theorem summand_int (hT : 0 < T) (j : ℕ) (a x t u : ℝ) (p : ℕ × ℕ) :
    Integrable (summand m₀ m₁ h₀ j T a x t u p) := by
  unfold summand
  by_cases h : p.1 ≡ p.2 [MOD j]
  · simp only [ite_eq_left h]
    exact (mode_int hT a p).mul_const _
  simpa only [ite_eq_right h] using! (show Integrable (fun _ : ℝ => (0:ℂ)) from integrable_zero _ _ _)
theorem summand_norm (j : ℕ) (T a x t u : ℝ) (p : ℕ × ℕ) (v : ℝ) :
    ‖summand m₀ m₁ h₀ j T a x t u p v‖ =
      ‖spec (window T) v‖ * Real.exp (a^2) *
      (if p.1 ≡ p.2 [MOD j] then ‖product (direct m₀ (x+a) t) (tinted m₁ h₀ (x-a) u) p‖ else 0) := by
  rw [summand]
  split
  · rw [norm_mul,mode_norm,mul_assoc,translate_norm,mul_assoc]
  rw [norm_zero,mul_zero]
theorem summand_sum (j : ℕ) (T a x t u : ℝ) :
    Summable (fun p => ∫ v : ℝ, ‖summand m₀ m₁ h₀ j T a x t u p v‖) := by
  simp_rw [summand_norm,integral_mul_const]
  apply Summable.mul_left
  apply Summable.of_nonneg_of_le _ _ (product_sum (direct_sum m₀ (x+a) t) (tinted_sum m₁ h₀ (x-a) u)).norm
  · intro p; split <;> positivity
  intro p
  split
  · exact le_rfl
  exact norm_nonneg _
theorem side_series (j : ℕ) (T a x t u v : ℝ) :
    (∑' p, summand m₀ m₁ h₀ j T a x t u p v) = side m₀ m₁ h₀ j T a x t u v := by
  rw [side,corr,← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [summand]
  split
  · rw [mode,mul_assoc,optical_product,mul_assoc]
  rw [mul_zero]
theorem side_total (hT : 0 < T) (j : ℕ) (a x t u : ℝ) :
    HasSum (fun p => ∫ v : ℝ, summand m₀ m₁ h₀ j T a x t u p v) (∫ v : ℝ, side m₀ m₁ h₀ j T a x t u v) := by
  have h := hasSum_integral_of_summable_integral_norm (summand_int m₀ m₁ h₀ hT j a x t u)
    (summand_sum m₀ m₁ h₀ j T a x t u)
  simpa only [side_series] using h
def kernelAt (j : ℕ) (T x t u : ℝ) (p : ℕ × ℕ) :=
  if p.1 ≡ p.2 [MOD j] then
    bell (argD T (sep p))^2 * product (direct m₀ x t) (tinted m₁ h₀ x u) p else 0
def complement (j : ℕ) (T x t u : ℝ) := ∑' p, kernelAt m₀ m₁ h₀ j T x t u p
def sideSum (j : ℕ) (T x t u : ℝ) :=
  (∫ v : ℝ, side m₀ m₁ h₀ j T 4 x t u v) + (∫ v : ℝ, side m₀ m₁ h₀ j T (-4) x t u v) +
    (∫ v : ℝ, side m₀ m₁ h₀ j T 0 x t u v) + ∫ v : ℝ, side m₀ m₁ h₀ j T 0 x t u v
set_option maxHeartbeats 800000 in
theorem complement_total (hT : 0 < T) (j : ℕ) (x t u : ℝ) :
    HasSum (kernelAt m₀ m₁ h₀ j T x t u) (sideSum m₀ m₁ h₀ j T x t u) := by
  have h₁ := side_total m₀ m₁ h₀ hT j 4 x t u
  have h₂ := side_total m₀ m₁ h₀ hT j (-4) x t u
  have h₀' := side_total m₀ m₁ h₀ hT j 0 x t u
  apply (((h₁.add h₂).add h₀').add h₀').congr_fun
  intro p
  have hi := summand_int m₀ m₁ h₀ hT j 4 x t u p
  have hi' := summand_int m₀ m₁ h₀ hT j (-4) x t u p
  have hz := summand_int m₀ m₁ h₀ hT j 0 x t u p
  rw [kernelAt,← integral_add hi hi',← integral_add (hi.fun_add hi') hz,
    ← integral_add ((hi.fun_add hi').fun_add hz) hz]
  by_cases h : p.1 ≡ p.2 [MOD j]
  · simp only [summand,ite_eq_left h,← add_mul,integral_mul_const,modes_eq hT]
  simp [summand,h]
theorem complement_eq (hT : 0 < T) (j : ℕ) (x t u : ℝ) :
    complement m₀ m₁ h₀ j T x t u = sideSum m₀ m₁ h₀ j T x t u :=
  (complement_total m₀ m₁ h₀ hT j x t u).tsum_eq
theorem kernelAt_diag (j n : ℕ) (T x t u : ℝ) : kernelAt m₀ m₁ h₀ j T x t u (n,n) = 0 := by
  simp [kernelAt,sep,argD,distC,bell]
  norm_num
theorem kernelAt_real (j : ℕ) (T x t u : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    kernelAt m₀ m₁ h₀ j T x t u (m,n) =
      if m ≡ n [MOD j] then bell (↑(T^2 * (((m:ℝ)-n)^2 / (m*n))))^2 *
        product (direct m₀ x t) (tinted m₁ h₀ x u) (m,n) else 0 := by
  rw [kernelAt,sep]
  simpa only using congrArg (fun z => if m ≡ n [MOD j] then
    bell z ^ 2 * product (direct m₀ x t) (tinted m₁ h₀ x u) (m,n) else 0)
    (argD_real (by positivity : (0:ℝ) < m) (by positivity : (0:ℝ) < n) T)
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Side
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
def adjusted (j : ℕ) (x T t v : ℝ) :=
  squares j (direct m₀ x (t+rate T v))
lemma adjusted_nn (j : ℕ) (x T t v : ℝ) : 0 ≤ adjusted m₀ j x T t v := squares_nn _ _
lemma adjusted_cont (hj : 1 ≤ j) (x T t : ℝ) :
    Continuous (adjusted m₀ j x T t) :=
  (Quartic.Lattice.pulse_cont hj m₀.sound x).comp (show Continuous (fun v => t+rate T v) by unfold rate;fun_prop)
lemma Costs.adjusted_bound (h : Costs m₀ ε x H) (hε : 0 < ε) (he : ε ≤ 1/2)
    (hj : 1 ≤ j) (t T : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∫ v in win n, adjusted m₀ j x T t v) ≤ measureCost ε H j T t * (n:ℝ)^3 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hy := width_pos T
  have hp : 0 < |t|+width T*n := by positivity
  have hb := affine_bound hy (zero_lt_one.trans_le hn') t (Quartic.Lattice.pulse_cont hj m₀.sound x)
    (fun _ => squares_nn _ _)
  simp only [adjusted,rate_width]
  refine hb.trans ?_
  refine (mul_le_mul_of_nonneg_left (h.price _ hj _ hp) (inv_nonneg.mpr hy.le)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (width_step hε he t (width_one T) hn')
    (mul_nonneg (h.nn j) (by positivity))).trans_eq ?_
  rw [measureCost,Real.mul_rpow (by positivity) hy.le]
  ring
def major (j : ℕ) (T a x t u v : ℝ) :=
  meter * (fee T)^2 *
    (adjusted m₀ j (x+a) T t v + adjusted m₁ j (x-a) T u v)
lemma side_dom (hj : 1 ≤ j) (hh : h₀.Mod j) (hT : 0 < T)
    (ha : |a| ≤ 4) (x t u v : ℝ) :
    ‖side m₀ m₁ h₀ j T a x t u v‖ ≤ tail v * major m₀ m₁ j T a x t u v := by
  have hm := Mask.control hh hj (direct_sum m₀ (x+a) (t+rate T v))
    (direct_sum m₁ (x-a) (u+rate T v))
  have he : Real.exp (a^2) ≤ Real.exp 16 := Real.exp_le_exp.mpr (by nlinarith [sq_abs a,abs_nonneg a])
  rw [side,norm_mul,norm_mul,factor_norm,tinted]
  have hv := tail_nn v
  refine (mul_le_mul (mul_le_mul (window_price hT v) he (by positivity) (by positivity))
    hm (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold major meter adjusted
  ring
lemma major_integral (hε : 0 < ε) (he : ε ≤ 1/2) (hj : 1 ≤ j)
    (h₁ : Costs m₀ ε (x+a) H) (h₂ : Costs m₁ ε (x-a) G₀)
    (t u T : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∫ v in win n, major m₀ m₁ j T a x t u v) ≤ meter * fee T^2 *
      (measureCost ε H j T t + measureCost ε G₀ j T u)*(n:ℝ)^3 := by
  have hm := meter_pos
  unfold major
  rw [win,integral_const_mul,integral_add (adjusted_cont m₀ hj _ _ _).integrableOn_Icc
    (adjusted_cont m₁ hj _ _ _).integrableOn_Icc,mul_assoc (meter*fee T^2),add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (h₁.adjusted_bound m₀ hε he hj t T n hn) (h₂.adjusted_bound m₁ hε he hj u T n hn))
    (by positivity)
lemma side_bound (hε : 0 < ε) (he : ε ≤ 1/2) (hj : 1 ≤ j) (hR : 0 < R)
    (hh : h₀.Mod j) (ha : |a| ≤ 4)
    (h₁ : Costs m₀ ε (x+a) H) (h₂ : Costs m₁ ε (x-a) G₀) (t u : ℝ) :
    ‖∫ v : ℝ, side m₀ m₁ h₀ j (R/j) a x t u v‖ ≤ cost*R^(1+2*ε)*
      (H j*(2*height t)^3 + G₀ j*(2*height u)^3) := by
  have hm := meter_pos
  have hp := FourierCost_pos
  have hn := h₁.nn j
  have ho := h₂.nn j
  have hwt := width_pos (R/j)
  have hat := height_pos t
  have hau := height_pos u
  have hh₁ : Continuous (major m₀ m₁ j (R/j) a x t u) :=
    continuous_const.mul ((adjusted_cont m₀ hj _ _ _).add (adjusted_cont m₁ hj _ _ _))
  have hh₂ (v : ℝ) : 0 ≤ major m₀ m₁ j (R/j) a x t u v := mul_nonneg
    (by positivity) (add_nonneg (adjusted_nn _ _ _ _ _ _) (adjusted_nn _ _ _ _ _ _))
  refine (exponential hh₁ hh₂ (by unfold measureCost; positivity)
    (major_integral m₀ m₁ hε he hj h₁ h₂ t u (R/j))
    (side_dom m₀ m₁ hj hh (by positivity) ha x t u)).trans ?_
  rw [mul_assoc meter, mul_add (fee _ ^ 2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
    (priced_measure hε he hj hR hn t) (priced_measure hε he hj hR ho u)) hm.le) hp.le).trans_eq ?_
  unfold cost
  ring
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Selected
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable {S : Finset ℕ} {W : ℕ → Mask}
lemma Costs.partial_le (h : Costs m₀ ε (x+a) H)
    (hh : ∀ J : ℕ, ∑ j ∈ Icc 1 J, H j ≤ C*Real.exp (ε/40*(x+a)))
    (hε : 0 < ε) (he : ε ≤ 1/2) (hC : 0 < C) (ha : |a| ≤ 4)
    (hs : ∀ j ∈ S, 1 ≤ j) :
    ∑ j ∈ S, H j ≤ C*Real.exp (ε/40*x)*Real.exp 4 := by
  have hl : S ⊆ Icc 1 (S.sup id) := fun j hj => mem_Icc.mpr ⟨hs j hj,le_sup (f:=id) hj⟩
  refine (sum_le_sum_of_subset_of_nonneg hl (fun j _ _ => h.nn j)).trans ((hh _).trans ?_)
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hε.le])) hC.le
def quota (ε C R x t u : ℝ) :=
  cost*R^(1+2*ε)*(C*Real.exp (ε/40*x)*Real.exp 4)*pairHeight t u
def modeSum (h : Mask) (j : ℕ) (R a x t u : ℝ) :=
  ∫ v : ℝ, side m₀ m₁ h j (R/j) a x t u v
lemma modes_le (hc : Costed m₀ ε C) (hd : Costed m₁ ε C) (hε : 0 < ε) (he : ε ≤ 1/2) (hC : 0 < C)
    (hR : 0 < R) (ha : |a| ≤ 4) (hs : ∀ j ∈ S, 1 ≤ j)
    (hw : ∀ j ∈ S, (W j).Mod j) (t u : ℝ) :
    ∑ j ∈ S, ‖modeSum m₀ m₁ (W j) j R a x t u‖ ≤ quota ε C R x t u := by
  obtain ⟨H,hH,h₁⟩ := hc (x+a)
  obtain ⟨G,hG,h₂⟩ := hd (x-a)
  have hl := hH.partial_le m₀ h₁ hε he hC ha hs
  have hr : ∑ j ∈ S, G j ≤ C*Real.exp (ε/40*x)*Real.exp 4 := by
    simp only [sub_eq_add_neg] at hG h₂
    exact hG.partial_le m₁ h₂ hε he hC (by rwa [abs_neg]) hs
  have hv := sum_le_sum (s:=S) fun j hj => side_bound m₀ m₁ hε he (hs j hj) hR (hw j hj) ha hH hG t u
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul] at hv
  have hc' := cost_pos
  have ht := height_pos t
  have hu := height_pos u
  refine hv.trans ?_
  rw [quota,pairHeight,mul_assoc (cost*_),mul_add (C*_*_)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hl (by positivity))
    (mul_le_mul_of_nonneg_right hr (by positivity))) (by positivity)
lemma four (hR : 0 < R) (hj : 1 ≤ j) (h : Mask) (x t u : ℝ) :
    ‖complement m₀ m₁ h j (R/j) x t u‖ ≤
      ‖modeSum m₀ m₁ h j R 4 x t u‖ + ‖modeSum m₀ m₁ h j R (-4) x t u‖ +
      ‖modeSum m₀ m₁ h j R 0 x t u‖ + ‖modeSum m₀ m₁ h j R 0 x t u‖ := by
  rw [complement_eq m₀ m₁ h (by positivity),sideSum]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
lemma finite_complements (hc : Costed m₀ ε C) (hd : Costed m₁ ε C) (hε : 0 < ε) (he : ε ≤ 1/2) (hC : 0 < C)
    (hR : 0 < R) (hs : ∀ j ∈ S, 1 ≤ j)
    (hw : ∀ j ∈ S, (W j).Mod j) (t u : ℝ) :
    ∑ j ∈ S, ‖complement m₀ m₁ (W j) j (R/j) x t u‖ ≤ 4*quota ε C R x t u := by
  have hh (a : ℝ) (ha : |a| ≤ 4) := modes_le (x:=x) m₀ m₁ hc hd hε he hC hR ha hs hw t u
  refine (sum_le_sum (s:=S) (fun j hj => four m₀ m₁ hR (hs j hj) (W j) x t u)).trans ?_
  simp only [Finset.sum_add_distrib]
  linarith only [hh 4 (by norm_num),hh (-4) (by norm_num),hh 0 (by norm_num)]
def selected (h : Mask) (b : ℕ) (R x t u : ℝ) (j : ℕ) :=
  if j = 0 then 0 else complement m₀ m₁ h (b*j) (R/↑(b*j:ℕ)) x t u
lemma selected_series {b : ℕ} (hc : Costed m₀ ε C) (hd : Costed m₁ ε C) (hε : 0 < ε) (he : ε ≤ 1/2) (hC : 0 < C)
    (hR : 0 < R) (hb : 0 < b) (hh : h₀.Mod b) (t u : ℝ) :
    Osc.L1 (selected m₀ m₁ h₀ b R x t u) (4*quota ε C R x t u) := by
  refine ⟨by simp [selected],fun n => ?_⟩
  let S := (Ioc 0 n).image (fun j => b*j)
  have hs (j) (hj : j ∈ S) : 1 ≤ j := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact Nat.mul_pos hb (mem_Ioc.mp hk).1
  have hw (j) (hj : j ∈ S) : h₀.Mod j := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact hh.mult (dvd_mul_right _ _)
  have ht := finite_complements (x:=x) m₀ m₁ (W:=fun _ => h₀) hc hd hε he hC hR hs hw t u
  unfold S at ht
  rw [Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hb he)] at ht
  exact le_trans (le_of_eq (sum_congr rfl (fun j hj =>
    by rw [selected,ite_eq_right (mem_Ioc.mp hj).1.ne']))) ht
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Modulus
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable (h₀ : Mask) (b : ℕ)
theorem direct_up (x t : ℝ) (n : ℕ) : (n:ℝ) * ‖direct m₀ x t n‖ =
    Real.exp (x+1/2) * ‖direct m₀ (x+1) t n‖ := by
  by_cases hn : n = 0
  · simp [hn,direct_zero]
  rw [direct_eq,direct_eq,norm_mul,norm_mul,phase_norm,phase_norm,
    mul_left_comm,mul_left_comm (Real.exp _),← Real.exp_add]
  have h : (n:ℝ) * Real.exp (-((x-Real.log n)^2)/2) =
      Real.exp (x+1/2+-((x+1-Real.log n)^2)/2) := by
    conv => lhs; lhs; rw [← Real.exp_log (by positivity : 0 < (n:ℝ))]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
theorem up_sum (x t : ℝ) : Summable (fun n : ℕ => (n:ℝ)*‖direct m₀ x t n‖) := by
  simp_rw [direct_up]
  exact (direct_sum m₀ _ _).norm.mul_left _
theorem up_tinted (x t : ℝ) : Summable (fun n : ℕ => (n:ℝ)*‖tinted m₁ h₀ x t n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (up_sum m₁ x t)
  rw [tinted,Mask.apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (h₀.bd _)) (by positivity)
def kernel (R x t u : ℝ) (c : ℕ) (p : ℕ × ℕ) :=
  if p.1 ≡ p.2 [MOD b*c] then
    (bellReal (((c:ℝ)*R)^2/(p.1*p.2:ℝ)):ℂ) * product (direct m₀ x t) (tinted m₁ h₀ x u) p else 0
def modulus (R x t u : ℝ) (c : ℕ) := ∑' p, kernel m₀ m₁ h₀ b R x t u c p
theorem kernel_majorant (R x t u : ℝ) (c : ℕ) (p : ℕ × ℕ) :
    ‖kernel m₀ m₁ h₀ b R x t u c p‖ ≤ (6 / R^2 / (c:ℝ)^2) *
      (((p.1:ℝ)*‖direct m₀ x t p.1‖)*((p.2:ℝ)*‖tinted m₁ h₀ x u p.2‖)) := by
  rw [kernel]
  split
  · rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (bellReal_nn _),product,
      norm_mul,RCLike.norm_conj]
    apply (mul_le_mul_of_nonneg_right (bellReal_le (by positivity)) (by positivity)).trans_eq
    rw [div_div_eq_mul_div,mul_pow]
    ring
  rw [norm_zero]; positivity
theorem kernel_sum (R x t u : ℝ) :
    Summable (fun p : ℕ × (ℕ × ℕ) => kernel m₀ m₁ h₀ b R x t u p.1 p.2) := by
  have hc : Summable (fun c : ℕ => 6 / R^2 / (c:ℝ)^2) := by
    simp_rw [div_eq_mul_inv]
    exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left _
  have hs := (up_sum m₀ x t).mul_of_nonneg (up_tinted m₁ h₀ x u) (fun n => by dsimp; positivity) (fun n => by dsimp; positivity)
  apply Summable.of_norm_bounded (hc.mul_of_nonneg hs (fun _ => by dsimp; positivity) (fun _ => by dsimp; positivity))
  rintro ⟨c,m,n⟩
  exact kernel_majorant m₀ m₁ h₀ b R x t u c (m,n)
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Switch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable (h₀ : Mask) {m n c b : ℕ}
def off (b : ℕ) (R x t u : ℝ) (c : ℕ) (p : ℕ × ℕ) :=
  if p.1 = p.2 then 0 else kernel m₀ m₁ h₀ b R x t u c p
def other (b : ℕ) (R x t u : ℝ) (j : ℕ) (p : ℕ × ℕ) :=
  kernelAt m₀ m₁ h₀ (b*j) (R/↑(b*j:ℕ)) x t u p
variable (R x t u : ℝ)
lemma off_zero (h : c ∉ (reducedDist b m n).divisors) :
    off m₀ m₁ h₀ b R x t u c (m,n) = 0 := by
  by_cases he : m = n
  · simp [he,off]
  have h₁ : ¬m ≡ n [MOD b*c] := fun hc => h (dist_mem.mpr ⟨he,hc⟩)
  simp [off,kernel,h₁]
lemma other_zero (h : c ∉ (reducedDist b m n).divisors) :
    other m₀ m₁ h₀ b R x t u c (m,n) = 0 := by
  by_cases he : m = n
  · rw [he,other,kernelAt_diag]
  have h₁ : ¬m ≡ n [MOD b*c] := fun hc => h (dist_mem.mpr ⟨he,hc⟩)
  simp [other,kernelAt,h₁]
theorem other_eq (h : c ∈ (reducedDist b m n).divisors) :
    other m₀ m₁ h₀ b R x t u c (m,n) = off m₀ m₁ h₀ b R x t u (reducedDist b m n/c) (m,n) := by
  obtain ⟨he,h₁⟩ := dist_mem.mp h
  have h₂ := dist_quotient h
  by_cases hm : m = 0
  · simp [other,off,kernelAt,kernel,product,tinted,Mask.apply,hm,direct_zero]
  by_cases hn : n = 0
  · simp [other,off,kernelAt,kernel,product,tinted,Mask.apply,hn,direct_zero]
  have hbc : 0 < (b*c:ℕ) := Nat.pos_of_dvd_of_pos (dist_dvd.mp h₁)
    (Nat.pos_of_ne_zero (mt Nat.eq_of_dist_eq_zero he))
  have ha : (R/↑(b*c:ℕ))^2 * (((m:ℝ)-n)^2/(m*n)) =
      (((reducedDist b m n/c:ℕ):ℝ)*R)^2 / (m*n) := by
    have hF : (m.dist n:ℝ) = ↑(b*c:ℕ) * ↑(reducedDist b m n/c:ℕ) := by
      rw [← Nat.cast_mul,dist_factor h]
    rw [← dist_square,hF]
    field_simp
  rw [other,kernelAt_real m₀ m₁ h₀ _ _ _ _ _ (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)]
  simp only [off,he,ite_false,kernel,h₁,h₂,ite_true,ha,bellReal_eq]
variable (b : ℕ)
lemma fine_series (j : ℕ) :
    selected m₀ m₁ h₀ b R x t u j = ∑' p, other m₀ m₁ h₀ b R x t u j p := by
  rw [selected]
  split
  · subst j
    symm
    refine (tsum_congr (g := fun _ => (0:ℂ)) ?_).trans tsum_zero
    rintro ⟨m,n⟩
    apply other_zero
    simp
  rfl
theorem shifted_sum {E : Type*} [NormedAddCommGroup E] (f : ℂ → E) (hf : f 0 = 0)
    (p : ℕ × ℕ) :
    HasSum (fun j => f (other m₀ m₁ h₀ b R x t u j p)) (∑' c, f (off m₀ m₁ h₀ b R x t u c p)) := by
  obtain ⟨m,n⟩ := p
  let s := (reducedDist b m n).divisors
  have h₁ : ∀ c ∉ s, f (off m₀ m₁ h₀ b R x t u c (m,n)) = 0 :=
    fun c hc => (congrArg f (off_zero m₀ m₁ h₀ R x t u hc)).trans hf
  rw [tsum_eq_sum h₁,← Nat.sum_div_divisors]
  have h₂ : ∀ j ∉ s, f (other m₀ m₁ h₀ b R x t u j (m,n)) = 0 :=
    fun j hj => (congrArg f (other_zero m₀ m₁ h₀ R x t u hj)).trans hf
  convert hasSum_sum_of_ne_finset_zero (L:=.unconditional ℕ) h₂ using 1
  exact sum_congr rfl fun j hj => (congrArg f (other_eq m₀ m₁ h₀ R x t u hj)).symm
theorem off_sum : Summable (Function.uncurry (off m₀ m₁ h₀ b R x t u)) := by
  apply Summable.of_norm_bounded (kernel_sum m₀ m₁ h₀ b R x t u).norm
  rintro ⟨c,m,n⟩
  simp only [Function.uncurry_apply_pair,off]
  split
  · rw [norm_zero]; exact norm_nonneg _
  exact le_rfl
theorem other_sum : Summable (Function.uncurry (other m₀ m₁ h₀ b R x t u)) := by
  have h := (off_sum m₀ m₁ h₀ R x t u b).norm.prod_symm.prod
  have hs := shifted_sum m₀ m₁ h₀ R x t u b norm (norm_zero)
  have ht : Summable (fun p : (ℕ × ℕ) × ℕ => ‖other m₀ m₁ h₀ b R x t u p.2 p.1‖) := by
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    exact ⟨fun p => (hs p).summable,h.congr fun p => (hs p).tsum_eq.symm⟩
  exact ht.prod_symm.of_norm
theorem sum_switch : (∑' c, ∑' p, off m₀ m₁ h₀ b R x t u c p) = ∑' j, selected m₀ m₁ h₀ b R x t u j := by
  simp_rw [fine_series]
  rw [← (off_sum m₀ m₁ h₀ R x t u b).tsum_comm,← (other_sum m₀ m₁ h₀ R x t u b).tsum_comm]
  exact tsum_congr fun p => (shifted_sum m₀ m₁ h₀ R x t u b id rfl p).tsum_eq.symm
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Separation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable (h₀ : Mask) (b : ℕ)
def diagonal (R x t u : ℝ) (c n : ℕ) :=
  (bellReal (((c:ℝ)*R)^2/(n*n:ℝ)):ℂ) * product (direct m₀ x t) (tinted m₁ h₀ x u) (n,n)
variable (R x t u : ℝ)
theorem diagonal_sum : Summable (Function.uncurry (diagonal m₀ m₁ h₀ R x t u)) := by
  have hi : Function.Injective (fun p : ℕ × ℕ => (p.1,p.2,p.2)) := by
    rintro ⟨c,m⟩ ⟨d,n⟩ h
    simpa using h
  have h := (kernel_sum m₀ m₁ h₀ 1 R x t u).comp_injective hi
  simpa only [Function.comp_def,kernel,Nat.ModEq.refl,ite_true] using! h
theorem kernel_off (c : ℕ) (p : ℕ × ℕ) :
    kernel m₀ m₁ h₀ b R x t u c p - off m₀ m₁ h₀ b R x t u c p =
      if p.1 = p.2 then diagonal m₀ m₁ h₀ R x t u c p.1 else 0 := by
  rcases p with ⟨m,n⟩
  by_cases he : m = n
  · simp [he,off,kernel,diagonal,Nat.ModEq.refl]
  simp [he,off]
theorem modulus_off (c : ℕ) :
    modulus m₀ m₁ h₀ b R x t u c - ∑' p, off m₀ m₁ h₀ b R x t u c p = ∑' n, diagonal m₀ m₁ h₀ R x t u c n := by
  have hs : Summable (kernel m₀ m₁ h₀ b R x t u c) := (kernel_sum m₀ m₁ h₀ b R x t u).prod_factor c
  have ho : Summable (off m₀ m₁ h₀ b R x t u c) := (off_sum m₀ m₁ h₀ R x t u b).prod_factor c
  rw [modulus,← hs.tsum_sub ho,(hs.sub ho).tsum_prod]
  simp [kernel_off]
theorem modulus_sum : Summable (modulus m₀ m₁ h₀ b R x t u) := (kernel_sum m₀ m₁ h₀ b R x t u).prod
def delta (c : ℕ) := ∑' p, off m₀ m₁ h₀ b R x t u c p
lemma delta_sum : Summable (delta m₀ m₁ h₀ b R x t u) := (off_sum m₀ m₁ h₀ R x t u b).prod
lemma switched (h₁ : Credit m₀ ε C) (h₂ : Credit m₁ ε C) (he : ε ≤ 1/2)
    (hR : 0 < R) (hb : 0 < b) (hh : h₀.Mod b) :
    ‖∑' c, delta m₀ m₁ h₀ b R x t u c‖ ≤ 4*quota ε (expense ε C) R x t u := by
  unfold delta
  rw [sum_switch]
  exact (selected_series m₀ m₁ (costed m₀ h₁) (costed m₁ h₂)
    h₁.rate he (expense_pos h₁.pos _) hR hb hh t u).total
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Mellin
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable (h₀ : Mask) (b : ℕ) {Q : ℝ} {c : ℕ}
theorem product_translate (a y : ℝ) (p : ℕ × ℕ) (x t u v : ℝ) :
    Outer.weight a y p x v * product (direct m₀ x t) (tinted m₁ h₀ x u) p =
      Outer.transfer a t u v * Outer.mult a y v *
      product (direct m₀ (x-a) (t-π*v)) (tinted m₁ h₀ (x-a) (u+π*v)) p := by
  simp only [product,tinted,Mask.apply,direct_eq,map_mul,Outer.weight,Outer.transfer,Outer.mult,Outer.shifted]
  rw [show 2*π*v = 2*(π*v) by ring]
  have he := Outer.phase_translate (x-Real.log p.1) (x-Real.log p.2) (Real.log y) t u a (π*v)
  rw [show x-Real.log p.1-a = x-a-Real.log p.1 by ring,
    show x-Real.log p.2-a = x-a-Real.log p.2 by ring] at he
  linear_combination spec (Outer.envelope a) v * conj (constant m₀ p.1) * constant m₁ p.2 * h₀.val p.2 * he
def atom (c : ℕ) (a Q x t u : ℝ) (p : ℕ × ℕ) (v : ℝ) :=
  if p.1 ≡ p.2 [MOD b*c] then
    Outer.weight a (c/Q) p x v * product (direct m₀ x t) (tinted m₁ h₀ x u) p else 0
def ray (c : ℕ) (a Q x t u : ℝ) (v : ℝ) :=
  Outer.transfer a t u v * Outer.mult a (c/Q) v *
    corr (b*c) (direct m₀ (x-a) (t-π*v)) (tinted m₁ h₀ (x-a) (u+π*v))
theorem atom_int (ha : -10 ≤ a) (ha' : a ≤ 1) (c : ℕ) (Q x t u : ℝ) (p : ℕ × ℕ) :
    Integrable (atom m₀ m₁ h₀ b c a Q x t u p) := by
  unfold atom
  by_cases h : p.1 ≡ p.2 [MOD b*c]
  · simp only [ite_eq_left h]
    exact (Outer.weight_int ha ha' _ _ _).mul_const _
  simpa only [ite_eq_right h] using!
    (show Integrable (fun _ : ℝ => (0:ℂ)) from integrable_zero _ _ _)
theorem atom_norm (c : ℕ) (a Q x t u : ℝ) (p : ℕ × ℕ) (v : ℝ) :
    ‖atom m₀ m₁ h₀ b c a Q x t u p v‖ =
    ‖spec (Outer.envelope a) v‖ * Real.exp (a^2) * Real.exp (2*a*Real.log (c/Q)) *
      (if p.1 ≡ p.2 [MOD b*c] then ‖product (direct m₀ (x-a) t) (tinted m₁ h₀ (x-a) u) p‖ else 0) := by
  rw [atom]
  split
  · rw [product_translate,norm_mul,norm_mul,Outer.transfer_norm,Outer.mult_norm]
    simp only [product,norm_mul,norm_conj,tinted,Mask.apply,direct_eq,phase_norm]
  rw [norm_zero,mul_zero]
theorem atom_sum (c : ℕ) (a Q x t u : ℝ) :
    Summable (fun p => ∫ v : ℝ, ‖atom m₀ m₁ h₀ b c a Q x t u p v‖) := by
  simp_rw [atom_norm,integral_mul_const]
  apply Summable.mul_left
  apply Summable.of_nonneg_of_le _ _ (product_sum (direct_sum m₀ (x-a) t) (tinted_sum m₁ h₀ (x-a) u)).norm
  · intro p; split <;> positivity
  intro p
  split
  · exact le_rfl
  exact norm_nonneg _
theorem ray_eq (c : ℕ) (a Q x t u v : ℝ) :
    (∑' p, atom m₀ m₁ h₀ b c a Q x t u p v) = ray m₀ m₁ h₀ b c a Q x t u v := by
  rw [ray,corr,← tsum_mul_left]
  apply tsum_congr
  intro p
  rw [atom]
  split
  · exact product_translate m₀ m₁ h₀ _ _ _ _ _ _ _
  rw [mul_zero]
theorem ray_integral (ha : -10 ≤ a) (ha' : a ≤ 1) (hc : 0 < c)
    (hq : 0 < Q) (hx : R = Real.exp x/Q) (t u : ℝ) :
    (∫ v : ℝ, ray m₀ m₁ h₀ b c a Q x t u v) = modulus m₀ m₁ h₀ b R x t u c := by
  simp_rw [← ray_eq]
  rw [← integral_tsum_of_summable_integral_norm (atom_int m₀ m₁ h₀ b ha ha' c Q x t u)
    (atom_sum m₀ m₁ h₀ b c a Q x t u),modulus]
  apply tsum_congr
  rintro ⟨m,n⟩
  by_cases he : m ≡ n [MOD b*c]
  · simp only [atom,he,ite_true,kernel,integral_mul_const,Outer.weight_inv ha ha']
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [product,tinted,Mask.apply,direct_zero]
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [product,tinted,Mask.apply,direct_zero]
    rw [Outer.position hc hm hn hq hx]
  simp [atom,he,kernel]
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Ray
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable {Q : ℝ} {c b : ℕ}
def drift (j : ℕ) (x t v : ℝ) :=
  squares j (direct m₀ x (t+π*v))
lemma drift_cont (hj : 1 ≤ j) (x t : ℝ) : Continuous (drift m₀ j x t) :=
  (Quartic.Lattice.pulse_cont hj m₀.sound x).comp
    (show Continuous fun v => t + π * v by fun_prop)
def charge (ε : ℝ) (H : ℕ → ℝ) (j : ℕ) (t : ℝ) :=
  H j * (j:ℝ)^(1+2*ε) * π^(1+2*ε) * (2*height t)^3
lemma Costs.drift_bound (h : Costs m₀ ε x H) (hε : 0 < ε) (he : ε ≤ 1/2)
    (hj : 1 ≤ j) (t : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∫ v in win n, drift m₀ j x t v) ≤ charge ε H j t * (n:ℝ)^3 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hy := Real.pi_pos
  have hp : 0 < |t|+π*n := by positivity
  have hb := affine_bound hy (zero_lt_one.trans_le hn') t
    (Quartic.Lattice.pulse_cont hj m₀.sound x) (fun _ => squares_nn _ _)
  refine hb.trans ?_
  refine (mul_le_mul_of_nonneg_left (h.price _ hj _ hp) (inv_nonneg.mpr hy.le)).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left
    (width_step hε he t (by linarith [Real.pi_gt_three] : 1 ≤ π) hn')
    (mul_nonneg (h.nn j) (by positivity))).trans_eq ?_
  unfold charge
  ring
def sumDrift (j : ℕ) (x t u v : ℝ) :=
  drift m₀ j x t (-v) + drift m₁ j x u v
lemma sumDrift_cont (hj : 1 ≤ j) (x t u : ℝ) : Continuous (sumDrift m₀ m₁ j x t u) :=
  ((drift_cont m₀ hj x t).comp continuous_neg).add (drift_cont m₁ hj x u)
lemma sumDrift_bound (hε : 0 < ε) (he : ε ≤ 1/2) (hj : 1 ≤ j)
    (h₁ : Costs m₀ ε x H) (h₂ : Costs m₁ ε x G₀)
    (t u : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (∫ v in win n, sumDrift m₀ m₁ j x t u v) ≤
      (charge ε H j t + charge ε G₀ j u)*(n:ℝ)^3 := by
  unfold sumDrift
  have hf : IntegrableOn (fun v => drift m₀ j x t (-v)) (win n) :=
    ((drift_cont m₀ hj x t).comp continuous_neg).integrableOn_Icc
  rw [integral_add hf ((drift_cont m₁ hj x u).integrableOn_Icc),
    Hybrid.win_flip (Nat.cast_nonneg n),add_mul]
  exact add_le_add (h₁.drift_bound m₀ hε he hj t n hn)
    (h₂.drift_bound m₁ hε he hj u n hn)
def tube (a y : ℝ) := (2*Outer.cost) * Real.exp (a^2) * Real.exp (2*a*Real.log y)
lemma tube_nn (a y : ℝ) : 0 ≤ tube a y := by
  have := Outer.cost_pos
  unfold tube
  positivity
lemma ray_norm (ha : -10 ≤ a) (ha' : a ≤ 1) (hb : 0 < b) (hc : 0 < c) (hh : h₀.Mod b)
    (Q x t u v : ℝ) :
    ‖ray m₀ m₁ h₀ b c a Q x t u v‖ ≤
      tail v * (tube a (c/Q) * sumDrift m₀ m₁ (b*c) (x-a) t u v) := by
  have hm := Mask.control (hh.mult (dvd_mul_right _ _)) (Nat.mul_pos hb hc)
    (direct_sum m₀ (x-a) (t-π*v)) (direct_sum m₁ (x-a) (u+π*v))
  have hv := (Outer.strip_bound ha ha').spec_bound v
  have h₁ := tail_nn v
  have h₂ := Outer.cost_pos
  rw [ray,norm_mul,norm_mul,Outer.transfer_norm,Outer.mult_norm,tinted]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv
    (by positivity)) (by positivity)) hm (norm_nonneg _) (by positivity)).trans_eq ?_
  simp only [tube,sumDrift,drift,mul_neg,sub_eq_add_neg]
  ring
lemma charge_nn (hj : 0 ≤ H j) (ε t : ℝ) : 0 ≤ charge ε H j t := by
  have := height_pos t
  unfold charge
  positivity
lemma via_ray (hε : 0 < ε) (he : ε ≤ 1/2) (ha : -10 ≤ a) (ha' : a ≤ 1)
    (hb : 0 < b) (hc : 0 < c) (hh : h₀.Mod b) (hq : 0 < Q) (hx : R = Real.exp x/Q)
    (h₁ : Costs m₀ ε (x-a) H) (h₂ : Costs m₁ ε (x-a) G₀) (t u : ℝ) :
    ‖modulus m₀ m₁ h₀ b R x t u c‖ ≤ FourierCost * (tube a (c/Q) *
      (charge ε H (b*c) t + charge ε G₀ (b*c) u)) := by
  rw [← ray_integral m₀ m₁ h₀ b ha ha' hc hq hx]
  have hj := Nat.mul_pos hb hc
  have ht := tube_nn a (c/Q)
  have hp := add_nonneg (charge_nn (h₁.nn (b*c)) ε t) (charge_nn (h₂.nn (b*c)) ε u)
  refine exponential (continuous_const.mul (sumDrift_cont m₀ m₁ hj (x-a) t u))
    (fun v => mul_nonneg ht (add_nonneg (squares_nn _ _) (squares_nn _ _)))
    (mul_nonneg ht hp) ?_ (ray_norm m₀ m₁ ha ha' hb hc hh Q x t u)
  intro n hn
  simp only [Pi.mul_apply,integral_const_mul,mul_assoc (tube _ _)]
  exact mul_le_mul_of_nonneg_left (sumDrift_bound m₀ m₁ hε he hj h₁ h₂ t u n hn) ht
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Ordinary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable {Q : ℝ} {c b : ℕ}
def drop (ε : ℝ) := -(1+2*ε)/2
def tariff (ε : ℝ) := FourierCost * (2*Outer.cost) * Real.exp ((drop ε)^2) * π^(1+2*ε)
lemma tariff_pos (ε : ℝ) : 0 < tariff ε := by
  have := FourierCost_pos
  have := Outer.cost_pos
  unfold tariff
  positivity
lemma cancellation (hb : 0 < b) (hc : 0 < c) (hq : 0 < Q) (ε : ℝ) :
    Real.exp (2*drop ε*Real.log (c/Q)) * (↑(b*c:ℕ):ℝ)^(1+2*ε) =
      ((b:ℝ)*Q)^(1+2*ε) := by
  have h₁ : 0 < (b:ℝ) := by positivity
  have h₂ : 0 < (c:ℝ) := by positivity
  rw [Nat.cast_mul,Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos (by positivity),
    ← Real.exp_add,Real.log_div h₂.ne' hq.ne',Real.log_mul h₁.ne' h₂.ne',
    Real.log_mul h₁.ne' hq.ne']
  unfold drop
  congr 1
  ring
lemma tariff_eq (hb : 0 < b) (hc : 0 < c) (hq : 0 < Q) (ε t u : ℝ) :
    FourierCost * (tube (drop ε) (c/Q) *
      (charge ε H (b*c) t + charge ε G₀ (b*c) u)) =
      tariff ε * ((b:ℝ)*Q)^(1+2*ε) *
        (H (b*c)*(2*height t)^3 + G₀ (b*c)*(2*height u)^3) := by
  rw [← cancellation hb hc hq]
  unfold tube charge tariff
  ring
def ordinary (ε C Q x t u : ℝ) :=
  tariff ε * Q^(1+2*ε) * (C * Real.exp (ε/40*x) * Real.exp 4) * pairHeight t u
lemma ordinary_bound (h₁ : Credit m₀ ε C) (h₂ : Credit m₁ ε C) (he : ε ≤ 1/2)
    (hb : 0 < b) (hh : h₀.Mod b) (hq : 0 < Q) (hx : R = Real.exp x/Q) (t u : ℝ) :
    Osc.L1 (modulus m₀ m₁ h₀ b R x t u)
      (ordinary ε (expense ε C) (b*Q) x t u) := by
  have hε := h₁.rate
  have hC := expense_pos h₁.pos ε
  have hd : -10 ≤ drop ε := by unfold drop;linarith
  have hd' : drop ε ≤ 1 := by unfold drop;linarith
  have hd'' : |-(drop ε)| ≤ 4 := by unfold drop;rw [abs_le];constructor <;> linarith
  obtain ⟨H,hH,h₁'⟩ := costed m₀ h₁ (x-drop ε)
  obtain ⟨G,hG,h₂'⟩ := costed m₁ h₂ (x-drop ε)
  refine ⟨by simp [modulus,kernel,bellReal],fun n => ?_⟩
  let S := (Ioc 0 n).image (fun c => b*c)
  have hs (j) (hj : j ∈ S) : 1 ≤ j := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact Nat.mul_pos hb (mem_Ioc.mp hk).1
  have hp c (hc : c ∈ Ioc 0 n) := (via_ray m₀ m₁ hε he hd hd' hb
    (mem_Ioc.mp hc).1 hh hq hx hH hG t u).trans_eq (tariff_eq hb (mem_Ioc.mp hc).1 hq ε t u)
  refine (sum_le_sum hp).trans ?_
  simp only [sub_eq_add_neg] at hH hG h₁' h₂'
  have hl := hH.partial_le m₀ h₁' hε he hC hd'' hs
  have hr := hG.partial_le m₁ h₂' hε he hC hd'' hs
  unfold S at hl hr
  rw [sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hb h)] at hl hr
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
  have ht := height_pos t
  have hu := height_pos u
  have hv := tariff_pos ε
  rw [ordinary,pairHeight,mul_assoc (tariff _ * _),mul_add (expense _ _ * _ * _)]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hl (by positivity))
    (mul_le_mul_of_nonneg_right hr (by positivity))) (by positivity)
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Diagonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable {Q : ℝ} {c b : ℕ}
open Quartic.Lattice (spread)
variable {h r l l' : ℕ} {D : ℝ}
def Small (ε D : ℝ) := ∀ n : ℕ, 0 < n →
  ‖m₀ n‖ * ‖m₁ n‖ ≤ D * (n:ℝ)^(ε/80)
lemma marked_bound (m : Datum) (hh : 0 < h) (hr : 0 < r) (hl : 0 < l)
    (hδ : 0 < δ) (hD : 0 < D) (hd : ∀ k : ℕ, tauD k ≤ D * (k:ℝ)^δ) (n : ℕ) :
    ‖Quartic.Lattice.marked m hh hr hl n‖ ≤ (D * ((h:ℝ)*r*n)^δ)^2 := by
  change ‖spread l (subseq m h r) n‖ ≤ _
  rw [spread]
  split
  · rw [subseq_apply]
    split
    · apply (coeff_bound m (h*(n/l))).trans
      refine pow_le_pow_left₀ (tauD_nn _) ((hd _).trans ?_) _
      rw [Nat.cast_mul]
      have hnr : (1:ℝ) ≤ r := by exact_mod_cast hr
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (mul_le_mul (le_mul_of_one_le_right (by positivity) hnr)
          (by exact_mod_cast Nat.div_le_self n l) (by positivity) (by positivity)) hδ.le) hD.le
    rw [norm_zero]
    positivity
  rw [norm_zero]
  positivity
lemma marked_small (m : Datum) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {h r l l' : ℕ} (hh : 0 < h) (hr : 0 < r) (hl : 0 < l) (hl' : 0 < l'),
      Small (Quartic.Lattice.marked m hh hr hl) (Quartic.Lattice.marked m hh hr hl') ε (D * ((h:ℝ)*r)^ε) := by
  have hd : 0 < ε/320 := by positivity
  obtain ⟨D,hD,h⟩ := div_price hd
  have hD' := zero_lt_one.trans_le hD
  refine ⟨D^4,by positivity,?_⟩
  intro a r l l' ha hr hl hl' n hn
  refine (mul_le_mul (marked_bound m ha hr hl hd hD' h n)
    (marked_bound m ha hr hl' hd hD' h n) (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_add,mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (a:ℝ)*r*n),
    show ε/320*(↑(2+2:ℕ):ℝ) = ε/80 by push_cast;ring,
    Real.mul_rpow (by positivity : 0 ≤ (a:ℝ)*r) (by positivity),← mul_assoc]
  have hs : 1 ≤ (a:ℝ)*r := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast ha) (by exact_mod_cast hr)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs (by linarith)) (by positivity)) (by positivity)
lemma bell_shrink (hz : 0 < x) (hε : 0 < ε) (he : ε ≤ 1/2) :
    bellReal x ≤ 6 * x^(drop ε) := by
  rcases le_total x 1 with h|h
  · have he' := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz h
      (by unfold drop;linarith : drop ε ≤ 0)
    refine le_trans (b:=(1:ℝ)^2) ?_ (by linarith)
    exact pow_le_pow_left₀ (by positivity)
      ((mul_le_of_le_one_right hz.le (Real.exp_le_one_iff.mpr (by linarith))).trans h) 2
  exact (bellReal_le hz.le).trans (by
    rw [div_eq_mul_inv,← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h
      (by unfold drop;linarith)) (by norm_num))
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Compare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable {Q : ℝ} {c b : ℕ}
open Quartic.Lattice (spread)
variable {h r l l' : ℕ} {D : ℝ}
lemma pair_norm (h : Small m₀ m₁ ε D) (h₀ : Mask) (x t u : ℝ) (hn : 0 < n) :
    ‖product (direct m₀ x t) (tinted m₁ h₀ x u) (n,n)‖ ≤
      D*(n:ℝ)^(ε/80)*(n:ℝ)⁻¹ * ‖(mass:ℂ)‖^2 * Real.exp (-((x-Real.log n)^2)) := by
  simp only [product,norm_mul,norm_conj,tinted,Mask.apply]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (h₀.bd _))
    (norm_nonneg _)).trans ?_
  simp only [direct_eq,norm_mul,constant,phase_norm]
  have he : (Real.exp (-((x-Real.log n)^2)/2))^2 = Real.exp (-((x-Real.log n)^2)) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  rw [← he,← Quartic.Lattice.norm_raw_sq hn]
  refine le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h n hn) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
set_option maxHeartbeats 600000 in
lemma gauss_drop (hε : 0 < ε) (he : ε ≤ 1/2) (hc : 0 < c) (hn : 0 < n)
    (hq : 0 < Q) (hx : R = Real.exp x/Q) :
    (((c:ℝ)*R)^2/(n*n:ℝ))^(drop ε) *
        ((n:ℝ)^(ε/80)*(n:ℝ)⁻¹ * Real.exp (-((x-Real.log n)^2))) ≤
      Real.exp 4 * Real.exp (ε/40*x) * Q^(1+2*ε) * decay (2*ε) c * decay (ε/80) n := by
  have hp : 0 < (n:ℝ) := by positivity
  have hc' : 0 < (c:ℝ) := by positivity
  rw [hx,← Real.rpow_neg_one,decay,decay,drop]
  simp only [Real.rpow_def_of_pos hp,Real.rpow_def_of_pos hc',Real.rpow_def_of_pos hq,
    Real.rpow_def_of_pos (by positivity :
      0 < ((c:ℝ)*(Real.exp x/Q))^2/(n*n:ℝ)),← Real.exp_add,Real.exp_le_exp]
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul hc'.ne' (by positivity),Real.log_div (Real.exp_pos _).ne' hq.ne',
    Real.log_exp,Real.log_mul hp.ne' hp.ne']
  push_cast
  have hu : (1+2*ε+ε/40)^2 ≤ 16 := by nlinarith
  linarith only [hu,sq_nonneg (2*(x-Real.log n)+1+2*ε+ε/40)]
def diagCharge (ε D Q x : ℝ) :=
  6*D*‖(mass:ℂ)‖^2*Real.exp 4*Real.exp (ε/40*x)*Q^(1+2*ε)
lemma diagonal_price (hε : 0 < ε) (he : ε ≤ 1/2) (hD : 0 ≤ D)
    (h : Small m₀ m₁ ε D) (hq : 0 < Q) (hx : R = Real.exp x/Q) (h₀ : Mask)
    (t u : ℝ) (hc : 0 < c) (n : ℕ) :
    ‖diagonal m₀ m₁ h₀ R x t u c n‖ ≤ diagCharge ε D Q x * decay (2*ε) c * decay (ε/80) n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp only [diagonal,norm_mul,product,direct_zero,norm_zero,map_zero,zero_mul,mul_zero]
    unfold diagCharge decay
    positivity
  have hr : 0 < R := hx ▸ div_pos (Real.exp_pos _) hq
  rw [diagonal,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (bellReal_nn _)]
  refine (mul_le_mul (bell_shrink (by positivity) hε he)
    (pair_norm m₀ m₁ h h₀ x t u hn) (norm_nonneg _) (by positivity)).trans ?_
  have hg := mul_le_mul_of_nonneg_left (gauss_drop hε he hc hn hq hx)
    (by positivity : 0 ≤ 6*D*‖(mass:ℂ)‖^2)
  unfold diagCharge
  exact (le_of_eq (by ring)).trans (hg.trans_eq (by ring))
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Subtract
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable {Q : ℝ} {c b : ℕ}
open Quartic.Lattice (spread)
variable {h r l l' : ℕ} {D : ℝ}
def diagCost (ε D : ℝ) :=
  6*D*‖(mass:ℂ)‖^2*Real.exp 4*decayCost (2*ε)*decayCost (ε/80)
lemma diagCost_nn (ε : ℝ) (hD : 0 ≤ D) : 0 ≤ diagCost ε D := by
  have := decayCost_nn (2*ε)
  have := decayCost_nn (ε/80)
  unfold diagCost
  positivity
lemma diagonal_total (hε : 0 < ε) (he : ε ≤ 1/2) (hD : 0 ≤ D)
    (h : Small m₀ m₁ ε D) (hq : 0 < Q) (hx : R = Real.exp x/Q) (h₀ : Mask)
    (t u : ℝ) :
    ‖∑' c, ∑' n, diagonal m₀ m₁ h₀ R x t u c n‖ ≤
      diagCost ε D * Real.exp (ε/40*x) * Q^(1+2*ε) := by
  have h₁ := decay_sum (show 0 < 2*ε by positivity)
  have h₂ := decay_sum (show 0 < ε/80 by positivity)
  have hs := diagonal_sum m₀ m₁ h₀ R x t u
  have ha : Summable (fun c => ∑' n, diagonal m₀ m₁ h₀ R x t u c n) := hs.prod
  refine (norm_tsum_le_tsum_norm ha.norm).trans ?_
  refine (ha.norm.tsum_le_tsum (g:=fun c =>
    diagCharge ε D Q x * decay (2*ε) c * decayCost (ε/80)) ?_
      ((h₁.mul_left _).mul_right _)).trans_eq ?_
  · intro c
    have hk : Summable (diagonal m₀ m₁ h₀ R x t u c) := hs.prod_factor c
    rcases Nat.eq_zero_or_pos c with rfl|hc
    · simp only [diagonal,Nat.cast_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,zero_div,bellReal,mul_zero,ofReal_zero,tsum_zero,norm_zero]
      exact mul_nonneg (mul_nonneg (by unfold diagCharge; positivity) (decay_nn _ _)) (decayCost_nn _)
    refine (norm_tsum_le_tsum_norm hk.norm).trans ?_
    rw [decayCost,← tsum_mul_left]
    exact hk.norm.tsum_le_tsum
      (diagonal_price m₀ m₁ hε he hD h hq hx h₀ t u hc) (h₂.mul_left _)
  rw [tsum_mul_right,tsum_mul_left]
  unfold diagCost diagCharge decayCost
  ring
lemma ordinary_off (h₁ : Credit m₀ ε C) (h₂ : Credit m₁ ε C) (he : ε ≤ 1/2)
    (hD : 0 ≤ D) (h : Small m₀ m₁ ε D)
    (hb : 0 < b) (hh : h₀.Mod b) (hq : 0 < Q) (hx : R = Real.exp x/Q) (t u : ℝ) :
    ‖∑' c, delta m₀ m₁ h₀ b R x t u c‖ ≤
      ordinary ε (expense ε C) (b*Q) x t u +
        diagCost ε D * Real.exp (ε/40*x) * Q^(1+2*ε) := by
  have hd := modulus_sum m₀ m₁ h₀ b R x t u
  have hg : Summable (fun c => ∑' n, diagonal m₀ m₁ h₀ R x t u c n) := (diagonal_sum m₀ m₁ h₀ R x t u).prod
  have heq c : delta m₀ m₁ h₀ b R x t u c =
      modulus m₀ m₁ h₀ b R x t u c - ∑' n, diagonal m₀ m₁ h₀ R x t u c n := by
    rw [← modulus_off,sub_sub_cancel,delta]
  simp_rw [heq]
  rw [hd.tsum_sub hg]
  exact (norm_sub_le _ _).trans (add_le_add
    (ordinary_bound m₀ m₁ h₁ h₂ he hb hh hq hx t u).total
    (diagonal_total m₀ m₁ h₁.rate he hD h hq hx h₀ t u))
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- Vary.Balance
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Band.Vary
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Quartic.Lattice (Packet Credit)
variable (m₀ m₁ : Packet)
variable {R T Y X B C x t u v a r ε δ : ℝ} {f g : ℕ → ℂ} {J : ℕ}
open Hybrid (win)
variable {G : ℕ → ℕ → ℝ} {A₀ : ℕ → ℝ} {H : ℕ → ℝ}
variable {U V : ℝ → ℝ} {F : ℝ → ℂ} {G₀ : ℕ → ℝ} {h₀ : Mask}
variable {Q : ℝ} {c b : ℕ}
open Quartic.Lattice (spread)
variable {h r l l' : ℕ} {D : ℝ}
def budget (ε C D : ℝ) :=
  (4*cost + tariff ε) * expense ε C * Real.exp 4 + diagCost ε D
lemma budget_pos (ε : ℝ) (hC : 0 < C) (hD : 0 ≤ D) : 0 < budget ε C D := by
  have := tariff_pos ε
  have := expense_pos hC ε
  have := cost_pos
  have := diagCost_nn ε hD
  unfold budget
  positivity
lemma both (h₁ : Credit m₀ ε C) (h₂ : Credit m₁ ε C) (he : ε ≤ 1/2)
    (hD : 0 ≤ D) (h : Small m₀ m₁ ε D)
    (hb : 0 < b) (hh : h₀.Mod b) (hq : 0 < Q) (hx : R = Real.exp x/Q) (t u : ℝ) :
    ‖∑' c, delta m₀ m₁ h₀ b R x t u c‖ ≤
      budget ε C D * Real.exp (ε/40*x) * pairHeight t u *
        min (R^(1+2*ε)) (((b:ℝ)*Q)^(1+2*ε)) := by
  have hr := div_pos (Real.exp_pos x) hq
  rw [← hx] at hr
  have hε := h₁.rate
  have hc := cost_pos
  have ht := tariff_pos ε
  have hp := expense_pos h₁.pos ε
  have hu := pairHeight_pos t u
  have hd := diagCost_nn ε hD
  have hv := budget_pos ε h₁.pos hD
  rw [mul_min_of_nonneg _ _ (by positivity),le_min_iff]
  constructor
  · refine (switched m₀ m₁ h₀ b R x t u h₁ h₂ he hr hb hh).trans ?_
    have hl : 4*cost*expense ε C*Real.exp 4 ≤ budget ε C D :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right ht.le) hp.le) (Real.exp_pos _).le).trans
        (le_add_of_nonneg_right hd)
    unfold quota
    refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le) hu.le)
      (by positivity))
  refine (ordinary_off m₀ m₁ h₁ h₂ he hD h hb hh hq hx t u).trans ?_
  have hq' : Q^(1+2*ε) ≤ ((b:ℝ)*Q)^(1+2*ε) := Real.rpow_le_rpow hq.le
    (le_mul_of_one_le_left hq.le (by exact_mod_cast hb)) (by positivity)
  unfold budget
  simp only [add_mul]
  apply add_le_add
  · unfold ordinary
    refine le_trans (le_of_eq (by ring)) (le_add_of_nonneg_left (by positivity))
  rw [mul_assoc (diagCost _ _ * _)]
  exact mul_le_mul_of_nonneg_left (hq'.trans (le_mul_of_one_le_left (by positivity)
    (pairHeight_one _ _))) (by positivity)
open Quartic.Lattice (packed)
theorem uniform (m : Datum) (hε : 0 < ε) (he : ε ≤ 1/2) :
    ∃ A : ℝ, 0 < A ∧ ∀ {h r l l' b : ℕ} (hh : 0 < h) (hr : 0 < r) (hl : 0 < l)
      (hl' : 0 < l') (h₀ : Mask), 0 < b → h₀.Mod b → ∀ (x t u R : ℝ), 0 < R →
      ‖∑' c, delta (Quartic.Lattice.marked m hh hr hl)
        (Quartic.Lattice.marked m hh hr hl') h₀ b R x t u c‖ ≤
        A * ((h:ℝ)*r)^ε * Real.exp (ε/40*x) * pairHeight t u *
          min (R^(1+2*ε)) (((b:ℝ)*(Real.exp x/R))^(1+2*ε)) := by
  obtain ⟨C,hC,hc⟩ := packed m hε (by linarith)
  obtain ⟨D,hD,hd⟩ := marked_small m hε
  refine ⟨budget ε C D,budget_pos ε hC hD.le,?_⟩
  intro h r l l' b hh hr hl hl' h₀ hb hm x t u R hR
  have hq := div_pos (Real.exp_pos x) hR
  have hx : R = Real.exp x/(Real.exp x/R) := (div_div_cancel₀ (Real.exp_pos _).ne').symm
  refine (both (Quartic.Lattice.marked m hh hr hl)
    (Quartic.Lattice.marked m hh hr hl') (hc hh hr hl) (hc hh hr hl') he
    (by positivity) (hd hh hr hl hl') hb hm hq hx t u).trans_eq ?_
  have heq : budget ε (C*((h:ℝ)*r)^ε) (D*((h:ℝ)*r)^ε) = budget ε C D*((h:ℝ)*r)^ε := by
    unfold budget expense diagCost
    ring
  rw [heq]
end GLPrime.Eisen.Quartic.Band.Vary
end
end

-- DiagonalMean.Orthogonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
def orth (q i j : ℕ) :=
  (∑ χ ∈ primitive q, conj (χ i) * χ j) / (q.totient:ℂ)
def cell (r d i j : ℕ) : ℂ :=
  if i.Coprime r ∧ j.Coprime r ∧ i.Coprime d ∧ i ≡ j [MOD d] then
    mu r * Dual.ratio r d else 0
lemma ratio_value (hd : 0 < d) (hr : 0 < r) :
    Dual.ratio r d = (d.totient:ℂ) / (r*d).totient := by
  simpa only [mul_one,Nat.mul_comm d r] using Dual.ratio_eq hd hr Nat.one_pos
lemma thru [NeZero q] (hr : 0 < r) (hd : 0 < d) (he : r*d=q) (i j : ℕ) :
    mu r * (∑ χ : DirichletCharacter ℂ q with χ.conductor ∣ d,
      conj (χ i) * χ j) / (q.totient:ℂ) = cell r d i j := by
  have hdq : d ∣ q := he ▸ dvd_mul_left _ _
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [Select.through hdq]
  simp_rw [lifted_apply _ hdq ((Nat.mul_comm d r).trans he)]
  rw [cell,ratio_value hd hr,he]
  by_cases hi : i.Coprime r
  · by_cases hj : j.Coprime r
    · simp only [ite_eq_left hi,ite_eq_left hj,and_iff_right hi,and_iff_right hj]
      rw [Quartic.orthogonal]
      split <;> simp [mul_div_assoc]
    simp [hj]
  simp [hi]
lemma orth_eq (hq : 0 < q) (i j : ℕ) :
    orth q i j = ∑ r ∈ q.divisors, cell r (q/r) i j := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [orth,Select.primitive_sum,Finset.sum_div]
  refine sum_congr rfl fun r hr => ?_
  have h := Nat.dvd_of_mem_divisors hr
  have h₀ := Nat.pos_of_mem_divisors hr
  exact thru h₀ (Nat.div_pos (Nat.le_of_dvd hq h) h₀) (Nat.mul_div_cancel' h) i j
lemma ratio_expand (hd : 0 < d) (r : ℕ) :
    Dual.ratio r d =
      ∑ l ∈ r.divisors, if l ∣ d then mu l / (l:ℂ) / r.totient else 0 := by
  by_cases hr : r = 0
  · simp [hr,Dual.ratio]
  have hg := Nat.gcd_pos_of_pos_left r hd
  let _ : NeZero (d.gcd r) := ⟨hg.ne'⟩
  have he : r.divisors.filter (· ∣ d) = (d.gcd r).divisors := by
    ext l
    simp only [mem_filter,Nat.mem_divisors,hr,hg.ne',ne_eq,not_false_eq_true,
      true_and,Nat.dvd_gcd_iff,and_comm]
  rw [← sum_filter,he,← Finset.sum_div,Select.sum_mobius,Dual.ratio]
  ring
lemma orth_bound (hq : 0 < q) (i j : ℕ) : ‖orth q i j‖ ≤ 1 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hp : (primitive q).card ≤ q.totient := by
    apply (card_le_univ _).trans
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [orth,norm_div,norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq),one_mul]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans ?_)
  · intro χ _
    rw [norm_mul,norm_conj]
    exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) (χ.norm_le_one _)
  simpa using (Nat.cast_le (α:=ℝ)).mpr hp
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- DiagonalMean.Gate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
def pin (r h c i j : ℕ) : ℂ :=
  if i.Coprime r ∧ j.Coprime r ∧ h ∣ i ∧ i ≡ j [MOD h*c] then
    mu r * mu h * Dual.ratio r (h*c) else 0
lemma pin_small (r h c i j : ℕ) : ‖pin r h c i j‖ ≤ 1 := by
  rw [pin]
  split
  · rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (Dual.ratio_norm _ _)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (Select.mu_small h)).trans (Select.mu_small r))
  simp
lemma pin_sum (hd : 0 < d) (r i j : ℕ) :
    cell r d i j = ∑ h ∈ d.divisors, pin r h (d/h) i j := by
  have h (h : ℕ) (hh : h ∈ d.divisors) :
      pin r h (d/h) i j =
        if i.Coprime r ∧ j.Coprime r ∧ i ≡ j [MOD d] then
          (if h ∣ i then mu h else 0) * (mu r * Dual.ratio r d) else 0 := by
    rw [pin,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hh)]
    split_ifs <;> first | tauto | ring
  rw [sum_congr rfl h,cell]
  by_cases hu : i.Coprime r ∧ j.Coprime r ∧ i ≡ j [MOD d]
  · simp only [ite_eq_left hu,← Finset.sum_mul,Select.sum_shared hd]
    simp only [show d.Coprime i ↔ i.Coprime d from Nat.coprime_comm]
    split_ifs <;> first | tauto | ring
  simp only [ite_eq_right hu,Finset.sum_const_zero]
  exact ite_eq_right (by tauto)
def pack (F : ℕ → ℕ → ℂ) (q : ℕ) :=
  ∑ r ∈ q.divisors, F r (q/r)
lemma pack_hasSum {F : ℕ → ℕ → ℂ} (hf : Summable (Function.uncurry F))
    (hz : ∀ i j, i*j=0 → F i j = 0) :
    HasSum (pack F) (∑' i, ∑' j, F i j) := by
  have hr : HasSum (Function.uncurry F) (∑' i, ∑' j, F i j) := hf.hasSum_iff.mpr hf.tsum_prod
  apply (hr.tsum_fiberwise (fun p : ℕ × ℕ => p.1*p.2)).congr_fun
  intro n
  rw [pack]
  by_cases hn : n = 0
  · subst n
    have h : ∀ z : (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' ({0} : Set ℕ),
        Function.uncurry F z.val = 0 := fun z => hz _ _ z.property
    simp [h]
  rw [show (fun p : ℕ × ℕ => p.1*p.2) ⁻¹' ({n} : Set ℕ) =
      ↑n.divisorsAntidiagonal by ext; simp [hn],
    Finset.tsum_subtype' n.divisorsAntidiagonal (Function.uncurry F)]
  exact (Nat.sum_divisorsAntidiagonal F (n:=n)).symm
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

end Ogp01AnglesTypicalProof
