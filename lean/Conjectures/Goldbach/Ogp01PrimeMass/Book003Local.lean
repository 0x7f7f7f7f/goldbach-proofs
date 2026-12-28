import Conjectures.Goldbach.Ogp01PrimeMass.Book002Engine
import Conjectures.Goldbach.Ogp06ModelDivisor.Dual.Bend
import Conjectures.Goldbach.RoughMaskedRelativeBrunSieve
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01PrimeMassProof

-- Local.Expansion
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open UpperHalfPlane
open scoped Manifold
variable {r t : ℤ}
lemma slash_im (M : ℕ) :
    (z/(M*z+1)).im = z.im/‖(M:ℂ)*z+1‖^2 := by
  rw [Complex.div_im,Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
    Complex.natCast_im,Complex.one_im,Complex.one_re]
  ring
lemma atkin_im (h : (p:ℤ)*r-t*M=1) (hz : 0 < z.im) :
    (atkin p M r t z).im = z.im / (‖(M:ℂ)*z+1‖^2*p) := by
  have hd : (M:ℂ)*z+1 ≠ 0 := by
    simpa using raw_ne (u:=1) (d:=1) (v:=0) (w:=M) (by ring) hz
  have he : atkin p M r t z = (t+z/(M*z+1))/p := by
    rw [atkin,show (p:ℂ)*(M*z+1) = (M*z+1)*p by ring,← div_div]
    refine congrArg (· / (p:ℂ)) ?_
    rw [div_eq_iff hd,add_mul,div_mul_cancel₀ _ hd]
    have hv : (p:ℂ)*r-t*M=1 := by exact_mod_cast h
    linear_combination z*hv
  rw [he,← Complex.ofReal_natCast (n:=p),Complex.div_ofReal_im,Complex.add_im,Complex.intCast_im,
    zero_add,slash_im M,div_div]
lemma sheet_moderate [NeZero p] (f : Form N k χ a) (h : (p:ℤ)*r-t*M=1) :
    ∃ C, Moderate k C (sheet p k a t M) := by
  obtain ⟨A,hA⟩ := form_bound f
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hn (z : ℂ) (hz : 0 < z.im) : (M:ℂ)*z+1 ≠ 0 := by
    simpa using raw_ne (u:=1) (d:=1) (v:=0) (w:=M) (by ring) hz
  have hc := hA.pos
  refine ⟨A*(p:ℝ)^((k:ℝ)/2),by positivity,fun z hz => ?_,fun z hz => ?_⟩
  · rw [show sheet p k a t M = _ from funext (atkin_sheet h a k)]
    have hg : DifferentiableAt ℂ (atkin p M r t) z := by
      have ht : DifferentiableAt ℂ (fun u : ℂ => (r:ℂ)*p*u+t) z := by fun_prop
      have hu : DifferentiableAt ℂ (fun u : ℂ => (p:ℂ)*(M*u+1)) z := by fun_prop
      exact ht.div hu (mul_ne_zero (by exact_mod_cast NeZero.ne p) (hn z hz))
    have hu : DifferentiableAt ℂ (fun u : ℂ => ((M:ℂ)*u+1)^k) z := by fun_prop
    exact ((hA.holo _ (atkin_pos h hz)).comp _ hg).div hu (pow_ne_zero _ (hn z hz))
  have hv := hA.growth _ (atkin_pos h hz)
  have hd := norm_pos_iff.mpr (hn z hz)
  rw [atkin_im h hz,Real.div_rpow hz.le (by positivity),Real.mul_rpow (sq_nonneg _) hp.le,
    ← Real.rpow_natCast_mul (by positivity),show ((2:ℕ):ℝ)*(k/2)=k by push_cast;ring,
    Real.rpow_natCast] at hv
  rw [atkin_sheet h,norm_div,norm_pow]
  have hu : 0 < (p:ℝ)^((k:ℝ)/2) := by positivity
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hv
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact hv.trans_eq (by ring)
lemma combo_moderate {A : ℝ} (h : Moderate k C F) (hg : Moderate k A G) (x y : ℂ) :
    ∃ B, Moderate k B fun z => (x*F z + G z) / y := by
  have hc := h.pos
  have ha := hg.pos
  refine ⟨(‖x‖*C+A)/‖y‖ + 1,by positivity,fun z hz => ?_,fun z hz => ?_⟩
  · exact (((h.holo _ hz).const_mul _).add (hg.holo _ hz)).div_const _
  rw [norm_div,div_mul_eq_mul_div]
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)) ?_
  rw [add_mul,norm_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.growth z hz) (norm_nonneg _)) (hg.growth z hz)
end GLPrime.Local
end
end

-- Local.Fourier
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open UpperHalfPlane
open scoped Manifold
variable {β : ℂ}
lemma q_expansion (hk : 2 ≤ k) (hm : Moderate k C F) (he : Rule M k (neb ψ) F) :
    ∃ b, b 0 = 0 ∧ Fourier b ∧ ∀ z : ℂ, 0 < z.im → series b z = F z := by
  let g : ℍ → ℂ := fun z => F z
  have hp : Function.Periodic (g ∘ ofComplex) ((1:ℝ):ℂ) := by
    apply periodic_comp_ofComplex
    intro z
    have ht := he 1 1 0 1 (by simp) (dvd_zero _) _ z.im_pos
    simpa [g,coe_vadd,neb,add_comm] using ht
  have hd : MDiff g := by
    rw [mdifferentiable_iff]
    have hf : DifferentiableOn ℂ F {z | 0 < z.im} :=
      fun z hz => (hm.holo z hz).differentiableWithinAt
    refine hf.congr ?_
    intro z hz
    simp [g,ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
  have h₀ : IsZeroAtImInfty g := by
    rw [isZeroAtImInfty_iff]
    intro ε hε
    refine ⟨max 1 (C/ε),fun z hz => ?_⟩
    have h₁ := (le_max_left _ _).trans hz
    have h₂ := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hz)
    have hv : z.im ≤ z.im^((k:ℝ)/2) := Real.self_le_rpow_of_one_le h₁
      (by have : (2:ℝ) ≤ k := by exact_mod_cast hk
          linarith)
    have h := hm.growth _ z.im_pos
    rw [coe_im] at h
    apply le_of_mul_le_mul_right _ z.im_pos
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (h.trans (h₂.trans_eq (mul_comm ..)))
  have hb := h₀.isBoundedAtImInfty
  let b := fun n => (qExpansion 1 g).coeff n
  have hs (z : ℂ) (hz : 0 < z.im) : HasSum (term b z) (F z) := by
    change HasSum (fun n => term b z n) (F z)
    simpa only [term_eq,b,g] using hasSum_qExpansion one_pos hp hd hb ⟨z,hz⟩
  refine ⟨b,?_,fun z hz => (hs z hz).summable,fun z hz => (hs z hz).tsum_eq⟩
  exact (qExpansion_coeff_zero one_pos (analyticAt_cuspFunction_zero one_pos hp hd hb) hp).trans
    h₀.valueAtInfty_eq_zero
def Restored (p : ℕ) (a b : ℕ → ℂ) (β : ℂ) : Prop :=
  ∀ n : ℕ, b n = a n + β * DM.stretch p b n
lemma recover [NeZero p] (f : Form N k χ a) (hb : Fourier b)
    (he : ∀ z : ℂ, 0 < z.im → series b z - β*series b (p*z) = series a z) :
    Restored p a b β := by
  let c := fun n => b n - β * DM.stretch p b n
  have hc (z : ℍ) : HasSum (fun n => c n • Function.Periodic.qParam 1 z ^ n) (waveFun a z) := by
    have hv := (hb _ z.im_pos).hasSum.sub ((stretch_sum hb p z.im_pos).mul_left β)
    have h := he _ z.im_pos
    unfold series at h
    rw [raise] at hv
    unfold series at hv
    rw [h] at hv
    change HasSum _ (∑' i, term a z i)
    refine hv.congr_fun fun i => ?_
    rw [← term_eq]
    simp only [term,c]
    ring
  have hu := @qExpansion_coeff_unique (ℍ → ℂ) ⟨id, Function.injective_id⟩ 1 (waveFun a) c
    one_pos (analyticAt_cuspFunction_zero (f:=waveFun a) (h:=1) one_pos
      (OGP.periodic a) f.wave.holo f.wave.bdd) hc
  intro n
  exact eq_add_of_sub_eq ((hu n).trans (f.wave.coeff n).symm)
end GLPrime.Local
end
end

-- Local.Restored
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {hMN : M ∣ N} {β : ℂ} {i l r s : ℕ}
lemma Restored.coprime (hb : Restored p a b β) (hn : ¬p ∣ n) : b n = a n := by
  simpa [DM.stretch,hn] using hb n
lemma Restored.multiple (hb : Restored p a b β) (hp : p.Prime) (m : ℕ) :
    b (p*m) = a (p*m) + β*b m := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [hb (p*m),stretch_eq]
lemma Restored.one (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a) :
    b 1 = 1 := (hb.coprime hp.not_dvd_one).trans f.one
lemma Restored.prime (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a) :
    b p = a p + β := by simpa [hb.one hp f] using hb.multiple hp 1
lemma Restored.factor (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a)
    (hn : p.Coprime n) (i : ℕ) : b (p^i*n) = b (p^i)*a n := by
  induction i with
  | zero => rw [pow_zero,one_mul,hb.one hp f,one_mul,hb.coprime (hp.coprime_iff_not_dvd.mp hn)]
  | succ i ih =>
    rw [pow_succ',mul_assoc,hb.multiple hp,hb.multiple hp,← mul_assoc,← pow_succ',
      f.mul _ _ (hn.pow_left _),ih]
    ring
lemma Restored.recurrence (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a)
    (hd : p ∣ N) (i : ℕ) :
    b (p^(i+2)) = (a p + β)*b (p^(i+1)) - (a p*β)*b (p^i) := by
  have he := hb.multiple hp (p^i)
  rw [← pow_succ',ramified_pow f hp hd] at he
  have hv := hb.multiple hp (p^(i+1))
  rw [← pow_succ',ramified_pow f hp hd] at hv
  rw [hv,pow_succ (a p) (i+1)]
  linear_combination -(a p)*he
lemma Restored.pair (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a)
    (hd : p ∣ N) (i j : ℕ) :
    b (p^(i+1))*b (p^(j+1)) = b (p^(i+j+2)) + (a p*β)*b (p^i)*b (p^j) := by
  induction j generalizing i with
  | zero =>
    rw [Nat.add_zero,pow_zero,hb.one hp f,pow_one,hb.prime hp f,hb.recurrence hp f hd]
    ring
  | succ j ih =>
    rw [hb.recurrence hp f hd (j),show i+(j+1)+2 = (i+1)+j+2 by omega]
    linear_combination ih (i+1) - b (p^(j+1))*hb.recurrence hp f hd i
theorem Restored.product (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a)
    (hd : p ∣ N) (i j : ℕ) :
    b (p^i)*b (p^j) = ∑ s ∈ range (min i j+1), (a p*β)^s * b (p^(i+j-2*s)) := by
  induction j generalizing i with
  | zero => simp [hb.one hp f]
  | succ j ih =>
    cases i with
    | zero => simp [hb.one hp f]
    | succ i =>
      rw [show min (i+1) (j+1) = min i j + 1 by omega,sum_range_succ',
        hb.pair hp f hd,show i+1+(j+1)-2*0 = i+j+2 by omega,pow_zero,one_mul,add_comm]
      refine congrArg (· + b (p^(i+j+2))) ?_
      rw [mul_assoc,ih,mul_sum]
      exact sum_congr rfl fun s _ => by rw [show i+1+(j+1)-2*(s+1) = i+j-2*s by omega,
        pow_succ',mul_assoc (a p*β)]
end GLPrime.Local
end
end

-- Local.Hecke
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {hMN : M ∣ N} {β : ℂ} {i l r s : ℕ}
lemma gcd_split (hm : p.Coprime m) (hn : p.Coprime n) (i j : ℕ) :
    Nat.gcd (p^i*m) (p^j*n) = p^(min i j) * Nat.gcd m n := by
  rcases le_total i j with h|h
  · rw [min_eq_left h,show p^j=p^i*p^(j-i) by rw [← pow_add,Nat.add_sub_of_le h],mul_assoc,Nat.gcd_mul_left,
      (hm.pow_left _).gcd_mul_left_cancel_right]
  rw [min_eq_right h,show p^i=p^j*p^(i-j) by rw [← pow_add,Nat.add_sub_of_le h],mul_assoc,
    Nat.gcd_mul_left,Nat.gcd_comm,(hn.pow_left _).gcd_mul_left_cancel_right,Nat.gcd_comm]
lemma split_sum (hp : p.Prime) (hm : p.Coprime m) (hn : p.Coprime n) (i j : ℕ)
    (g : ℕ → ℂ) :
    (∑ d ∈ (Nat.gcd (p^i*m) (p^j*n)).divisors, g d) =
      ∑ s ∈ range (min i j+1), ∑ r ∈ (m.gcd n).divisors, g (p^s*r) := by
  have hc := (hm.of_dvd_right (Nat.gcd_dvd_left m n)).pow_left (min i j)
  rw [gcd_split hm hn,hc.divisors_mul,sum_map]
  let f (d : ℕ × ℕ) := g (d.1*d.2)
  refine (sum_attach ((p^(min i j)).divisors ×ˢ (m.gcd n).divisors) f).trans ?_
  rw [sum_product,Nat.sum_divisors_prime_pow hp]
lemma quotient_split (hp : p.Prime) (hs : s ≤ min i j) (hr : r ∈ (m.gcd n).divisors) :
    (p^i*m*(p^j*n))/(p^s*r)^2 = p^(i+j-2*s)*(m*n/r^2) := by
  have hr' := (Nat.mem_divisors.mp hr).1
  have hh : r^2 ∣ m*n := by
    rw [sq]
    exact mul_dvd_mul (hr'.trans (Nat.gcd_dvd_left _ _)) (hr'.trans (Nat.gcd_dvd_right _ _))
  have h₁ := Nat.pos_of_mem_divisors hr
  have := hp.pos
  symm
  apply Nat.eq_div_of_mul_eq_right (by positivity)
  rw [mul_pow,← pow_mul,mul_mul_mul_comm,Nat.mul_div_cancel' hh,← pow_add,
    Nat.mul_comm s 2,Nat.add_sub_of_le (by omega),mul_mul_mul_comm (p^i) m,← pow_add]
lemma char_free (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (hc : p.Coprime m) : χ m = ψ m := by
  by_cases ht : m.Coprime M
  · have hn : m.Coprime N := hN.symm ▸ hc.symm.mul_right ht
    rw [hχ]
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hMN hn.isCoprime
  have hn : ¬m.Coprime N := fun h => ht (h.of_dvd_right hMN)
  rw [MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp hn),
    MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp ht)]
theorem Restored.hecke (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a)
    (hχ : χ = DirichletCharacter.changeLevel hMN ψ) (hN : N = p*M)
    (hβ : a p*β = ψ p * (p:ℂ)^(k-1)) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    b m * b n = ∑ r ∈ (m.gcd n).divisors, ψ r*(r:ℂ)^(k-1)*b (m*n/r^2) := by
  obtain ⟨i,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  obtain ⟨j,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hu := hp.coprime_iff_not_dvd.mpr hu
  have hv := hp.coprime_iff_not_dvd.mpr hv
  have hd : p ∣ N := hN.symm ▸ dvd_mul_right _ _
  rw [hb.factor hp f hu,hb.factor hp f hv,mul_mul_mul_comm,hb.product hp f hd,
    f.hecke u v (Nat.pos_of_mul_pos_left hm) (Nat.pos_of_mul_pos_left hn),
    split_sum hp hu hv,sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have he := (Nat.mem_divisors.mp hr).1
  have he' : r^2 ∣ u*v := by
    rw [sq]
    exact mul_dvd_mul (he.trans (Nat.gcd_dvd_left _ _)) (he.trans (Nat.gcd_dvd_right _ _))
  have hc := hu.of_dvd_right (he.trans (Nat.gcd_dvd_left _ _))
  have hc' := (hu.mul_right hv).of_dvd_right (Nat.div_dvd_of_dvd he')
  rw [quotient_split hp (Nat.lt_succ_iff.mp (mem_range.mp hs)) hr,hb.factor hp f hc',
    hβ,char_free hχ hN hc]
  simp only [Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,mul_pow]
  ring
end GLPrime.Local
end
end

-- Local.Clean
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {hMN : M ∣ N} {β : ℂ} {i l r s : ℕ}
open HolShift
lemma partner (a : ℕ → ℂ) (hp : p.Prime) (ψ : DirichletCharacter ℂ M)
    (ha : root k p < ‖a p‖) :
    ∃ β : ℂ, a p*β = ψ p*(p:ℂ)^(k-1) ∧ p*a p-β ≠ 0 := by
  have hr := root_pos k hp
  have h₀ := norm_pos_iff.mp (hr.trans ha)
  refine ⟨ψ p*(p:ℂ)^(k-1) / a p,mul_div_cancel₀ _ h₀,?_⟩
  intro he
  have hh := (eq_div_iff h₀).mp (sub_eq_zero.mp he)
  have hv := congrArg norm hh
  rw [norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,← root_sq] at hv
  have hk := (mul_le_of_le_one_left (sq_nonneg (root k p)) (ψ.norm_le_one p))
  have hh' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  nlinarith [mul_le_mul_of_nonneg_right hh' (sq_nonneg ‖a p‖)]
variable [Fact p.Prime] {t v : ℤ}
def cleaned (p M k : ℕ) (a : ℕ → ℂ) (t : ℤ) (β : ℂ) (z : ℂ) :=
  enlarged p M k a t z / (p*a p-β)
lemma clean_rule (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (h : (p:ℤ)*v-t*M=1) (β : ℂ) :
    Rule M k (neb ψ) (cleaned p M k a t β) := by
  intro u v W d hd hw z hz
  rw [cleaned,cleaned,enlarged_rule f hχ hN h _ _ _ _ hd hw z hz,mul_div_assoc]
lemma clean_moderate (f : Form N k χ a) (h : (p:ℤ)*v-t*M=1) (β : ℂ) :
    ∃ C, Moderate k C (cleaned p M k a t β) := by
  obtain ⟨_,hC⟩ := form_bound f
  obtain ⟨_,hA⟩ := sheet_moderate f h
  exact combo_moderate hC hA _ _
lemma clean_diff (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (h : (p:ℤ)*v-t*M=1) (ha : a p ≠ 0)
    (hβ : a p*β = ψ p*(p:ℂ)^(k-1)) (hc : p*a p-β ≠ 0) (hz : 0 < z.im) :
    cleaned p M k a t β z - β*cleaned p M k a t β (p*z) = series a z := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  have hv := trace_dilate f hχ hN h hz
  have he : ψ p * p^k = p*a p*β := by
    rw [mul_assoc,hβ,mul_left_comm,← pow_succ',Nat.sub_add_cancel (by have := f.weight;omega)]
  rw [he] at hv
  rw [cleaned,cleaned,← mul_div_assoc,← sub_div,div_eq_iff hc,enlarged]
  apply mul_left_cancel₀ (mul_ne_zero hp ha)
  linear_combination -hv
theorem produce (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (hpM : p.Coprime M) (ha : root k p < ‖a p‖) :
    ∃ b β, Form M k ψ b ∧ (∀ n : ℕ, ¬p ∣ n → b n = a n) ∧ a p+β = b p ∧ a p*β = ψ p * (p:ℂ)^(k-1) := by
  have hp := Fact.out (p:=p.Prime)
  have ha' := norm_pos_iff.mp ((root_pos k hp).trans ha)
  obtain ⟨β,hβ,hc⟩ := partner a hp ψ ha
  obtain ⟨t,v,h⟩ := special hpM
  obtain ⟨C,hC⟩ := clean_moderate f h β
  have hg := clean_rule f hχ hN h β
  obtain ⟨b,h₀,hb,he⟩ := q_expansion f.weight hC hg
  have hr : Restored p a b β := by
    refine recover f hb (fun z hz => ?_)
    rw [he z hz,he _ (dil_pos p hz)]
    exact clean_diff f hχ hN h ha' hβ hc hz
  refine ⟨b,β,⟨Nat.pos_of_dvd_of_pos hMN f.level,f.weight,h₀,hr.one hp f,hb,
    ⟨C,hC.pos,fun z hz => ?_⟩,?_,hr.hecke hp f hχ hN hβ⟩,fun n hn => hr.coprime hn,(hr.prime hp f).symm,hβ⟩
  · rw [he z hz]
    exact hC.growth _ hz
  intro u v W d hd hw z hz
  rw [he _ (raw_pos hd hz),he z hz]
  exact hg u v W d hd hw z hz
end GLPrime.Local
end
end

-- Local.Main
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open HolShift
theorem descend_large (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N)
    (ha : 1 < absolute k a p) :
    ∃ M : ℕ, M ∣ N ∧ p.Coprime M ∧ ∃ (ψ : DirichletCharacter ℂ M) (b : ℕ → ℂ) (β : ℂ),
      Form M k ψ b ∧ (∀ n : ℕ, ¬p ∣ n → b n = a n) ∧ a p + β = b p ∧
      a p * β = ψ p * (p:ℂ)^(k-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hr := root_pos k hp
  have ha' : root k p < ‖a p‖ := by
    rw [← abs_mul_root f.weight hp]
    exact lt_mul_of_one_lt_left hr ha
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    obtain ⟨M,hN⟩ := hd
    by_cases hc : χ.FactorsThrough M
    · obtain ⟨hMN,ψ,hχ⟩ := hc
      by_cases hm : p ∣ M
      · have ht : M < N := by
          have hu := Nat.pos_of_dvd_of_pos hMN f.level
          rw [hN]
          exact lt_mul_of_one_lt_left hu hp.one_lt
        have g := descend f hχ hN hm (norm_pos_iff.mp (hr.trans ha'))
        obtain ⟨Q,hQ,hu,h⟩ := ih M ht g hm
        exact ⟨Q,hQ.trans hMN,hu,h⟩
      have ht := hp.coprime_iff_not_dvd.mpr hm
      exact ⟨M,hMN,ht,ψ,produce f hχ hN ht ha'⟩
    exact (ha.ne' (primitive f hN hc)).elim
end GLPrime.Local
end
end

-- PrimeMass.Semi.Partition
section
open Finset
namespace IwaniecShift.Mixed
class Halves (conductor : outParam ℕ) where
  label : ℕ → ℕ
  nonunit (n : ℕ) (hn : ¬ n.Coprime conductor) : label n = 0
  mertens {a : ℕ} (ha : a = 1 ∨ a = 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      |(∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ min p (label p) = a),
          Real.log p / p) - Real.log n / 2| ≤ K
end IwaniecShift.Mixed
end

-- PrimeMass.Brun
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Brun
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
def Primes (P : Finset ℕ) (z : ℝ) := ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ (p:ℝ) < z
def Local (P : Finset ℕ) (a : ℕ → ℝ) := ∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 2 / ((p:ℝ)-1)
def prod (P : Finset ℕ) (a : ℕ → ℝ) := ∏ p ∈ P, (1-a p)
def value (F : Finset (Finset ℕ)) (a : ℕ → ℝ) :=
  ∑ D ∈ F, (-1:ℝ)^D.card * ∏ p ∈ D, a p
lemma half (hp : Primes P z) {a : ℕ → ℝ} (ha : Local P a) (p : ℕ) (hm : p ∈ P) :
    0 ≤ a p ∧ a p ≤ 1/2 := by
  have ht : (5:ℝ) ≤ p := by exact_mod_cast (hp p hm).2.1
  exact ⟨(ha p hm).1, (ha p hm).2.trans ((div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr
    (by linarith))⟩
lemma blocks (hp : Primes P z) :
    ∃ h : ℕ, 0 < h ∧ ∃ b : ℕ → Fin h, ∀ p ∈ P,
      log z / (2:ℝ)^((b p).val+1) ≤ log p ∧ log p < log z / (2:ℝ)^(b p).val := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (log z / log 2) (by norm_num : (1:ℝ) < 2)
  let T (j : ℕ) := log z / (2:ℝ)^j
  have pick (p : ℕ) : ∃ j : Fin (m+1), p ∈ P → T (j.val+1) ≤ log p ∧ log p < T j.val := by
    by_cases h : p ∈ P
    · obtain ⟨_,h5,hz'⟩ := hp p h
      have ht : (2:ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
      have h0 : log p < T 0 := by simpa [T] using Real.log_lt_log (by linarith : (0:ℝ)<p) hz'
      have he : T (m+1) ≤ log p := by
        refine le_trans ?_ (Real.log_le_log (by norm_num) ht)
        unfold T
        rw [div_le_iff₀ (by positivity)]
        refine (div_lt_iff₀' (Real.log_pos (by norm_num : (1:ℝ)<2)) |>.mp ?_).le
        exact hm.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m))
      have ex : ∃ i, T (i+1) ≤ log p := ⟨m,he⟩
      let j := Nat.find ex
      have hj : j ≤ m := Nat.find_min' ex he
      refine ⟨⟨j,Nat.lt_succ_iff.mpr hj⟩, fun _ => ⟨Nat.find_spec ex, ?_⟩⟩
      change log p < T j
      by_cases hzero : j = 0
      · rwa [hzero]
      have hmin : ¬ T (j-1+1) ≤ log p := Nat.find_min ex (show j-1 < j by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hmin
      exact lt_of_not_ge hmin
    · exact ⟨0, fun H => (h H).elim⟩
  choose b hb using pick
  exact ⟨m+1,by omega,b,hb⟩
lemma block_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℝ) (P : Finset ℕ), 1 < z → Primes P z →
      ∀ {h : ℕ} (b : ℕ → Fin h), (∀ p ∈ P,
      log z / (2:ℝ)^((b p).val+1) ≤ log p ∧ log p < log z / (2:ℝ)^(b p).val) →
      ∀ a, Local P a → ∀ j, ∑ p ∈ P.filter (fun p => b p = j), a p ≤ C := by
  obtain ⟨C,hc,hu⟩ := Masked.prime_bound
  refine ⟨2*C,by positivity,?_⟩
  intro z P hz hp h b hb a ha j
  let T := P.filter (fun p => b p = j)
  let X := exp (log z / (2:ℝ)^(j.val+1))
  have hx : 1 < X := Real.one_lt_exp_iff.mpr (div_pos (Real.log_pos hz) (by positivity))
  calc
    _ ≤ ∑ p ∈ T, 2 * (1/((p:ℝ)-1)) := by
      refine sum_le_sum fun p hm => ?_
      simpa [div_eq_mul_inv] using (ha p (mem_filter.mp hm).1).2
    _ ≤ 2*C := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (hu X T hx ?_) (by norm_num)
      intro p hm
      obtain ⟨h,he⟩ := mem_filter.mp hm
      obtain ⟨hpr,h5,_⟩ := hp p h
      have h0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
      have hbb := hb p h
      rw [he] at hbb
      refine ⟨hpr,by omega,?_,?_⟩
      · exact (Real.exp_le_exp.mpr hbb.1).trans_eq (Real.exp_log h0)
      · have hs : X^2 = exp (log z / (2:ℝ)^j.val) := by
          unfold X
          rw [sq,← Real.exp_add]
          congr 1
          rw [pow_succ]
          field_simp
          ring
        rw [hs,← Real.log_lt_log_iff (by positivity : (0:ℝ) < p) (by positivity),Real.log_exp]
        exact hbb.2
def Bracket (P : Finset ℕ) (R : ℝ) (l u : Finset (Finset ℕ)) : Prop :=
  u ⊆ l ∧ (∀ D ∈ l, D ⊆ P ∧ ((∏ p ∈ D, p : ℕ):ℝ) ≤ R) ∧
  (∀ a, (∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 1) → value l a ≤ prod P a ∧ prod P a ≤ value u a) ∧
  (∀ a, Local P a → value u a - value l a ≤ prod P a / 2)
def Precise (P : Finset ℕ) (R : ℝ) (l u : Finset (Finset ℕ)) (κ : ℝ) : Prop :=
  u ⊆ l ∧ (∀ D ∈ l, D ⊆ P ∧ ((∏ p ∈ D, p : ℕ):ℝ) ≤ R) ∧
  (∀ a, (∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 1) → value l a ≤ prod P a ∧ prod P a ≤ value u a) ∧
  (∀ a, Local P a → value u a - value l a ≤ κ * prod P a)
open CyanBonferroni738 in
theorem precise {κ : ℝ} (hκ : 0 < κ) : ∃ n : ℕ, 0 < n ∧ ∀ (z : ℝ) (P : Finset ℕ), 1 < z → Primes P z →
    ∃ l u, Precise P (z^n) l u κ := by
  obtain ⟨C,_,hc⟩ := block_bound
  let A := 2 * exp (exp 1*C+2*C)
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (log (A*exp A / κ))
  have hm' : A * exp (-(m:ℝ)) * exp A ≤ κ := by
    have ht := (Real.log_lt_iff_lt_exp (by positivity : 0 < A*exp A / κ)).mp hm
    rw [Real.exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div]
    rw [div_lt_iff₀' hκ] at ht
    exact (div_le_iff₀ (by positivity)).mpr ht.le
  refine ⟨4*m+6,by omega,?_⟩
  intro z P hz hp
  obtain ⟨h,hh,b,hb⟩ := blocks hp
  let T := fun j : Fin h => P.filter (fun p => b p = j)
  let k := fun j : Fin h => 2*(m+j.val)
  let ok := fun D : Finset ℕ => ∀ j, (D ∩ T j).card ≤ k j
  let extra := fun D : Finset ℕ => ∃ j, (D ∩ T j).card = k j+1 ∧
    ∀ i, i ≠ j → (D ∩ T i).card ≤ k i
  let U := P.powerset.filter ok
  let L := P.powerset.filter (fun D => ok D ∨ extra D)
  have hs (a) (ha : ∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 1) :=
    Conjectures.Goldbach.FixedEvenBlockBonferroniBracketsAndLevel P h m b a
      (fun p => log p) (log z) hh (Real.log_pos hz).le fun p H =>
        ⟨(ha p H).1,(ha p H).2,Real.log_nonneg (by exact_mod_cast (hp p H).1.pos),(hb p H).2.le⟩
  refine ⟨L,U,fun D hD => mem_filter.mpr
    ⟨(mem_filter.mp hD).1,Or.inl (mem_filter.mp hD).2⟩,?_,?_,?_⟩
  · intro D hD
    obtain ⟨hd,he⟩ := mem_filter.mp hD
    have hsub := mem_powerset.mp hd
    refine ⟨hsub,?_⟩
    have ht := (hs (fun _ => 0) fun _ _ => ⟨le_rfl,zero_le_one⟩).2.2.2.2.2 D hd he
    have h0 : ∀ p ∈ D, 0 < (p:ℝ) := fun p H => by exact_mod_cast (hp p (hsub H)).1.pos
    rw [Nat.cast_prod,← Real.log_le_log_iff (Finset.prod_pos h0)
      (pow_pos (by linarith) _),Real.log_pow,Real.log_prod (fun p H => (h0 p H).ne')]
    push_cast
    linarith
  · intro a ha
    exact ⟨(hs a ha).2.1,(hs a ha).2.2.1⟩
  intro a ha
  have h1 (p) (H : p ∈ P) : 0 ≤ a p ∧ a p ≤ 1 :=
    ⟨(ha p H).1,by linarith [(half hp ha p H).2]⟩
  let u (j) := trunc a (T j) (k j)
  let e (j) := Masked.layer a (T j) (k j + 1)
  let v (j) := prod (T j) a
  let d (j) := exp (exp 1*C+2*C - (k j:ℝ))
  have hv (j) : 0 ≤ v j :=
    prod_nonneg fun p H => sub_nonneg.mpr (h1 p (mem_filter.mp H).1).2
  have hrel (j) : e j ≤ d j * v j := by
    refine (Masked.rel_layer a (T j) (k j+1) C
      (fun p H => half hp ha p (mem_filter.mp H).1) (hc z P hz hp b hb a ha j)).trans ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by push_cast; linarith)) (hv j)
  have hd : (∑ j, d j) ≤ A * exp (-(m:ℝ)) := Masked.decay m C le_rfl
  have hd' := hd.trans (mul_le_of_le_one_right hA.le
    (Real.exp_le_one_iff.mpr (by simp)))
  have hu : value U a - value L a = ∑ j, e j * ∏ i ∈ univ.erase j, u i :=
    (hs a h1).2.2.2.2.1
  have hvf : prod P a = ∏ j, v j := (prod_fiberwise P b (fun p => 1-a p)).symm
  rw [hu,hvf]
  refine (Masked.combine univ u v e d hv (hs a h1).1
    (fun j => (Real.exp_pos _).le) hrel).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => hv j)
  exact (mul_le_mul hd (Real.exp_le_exp.mpr hd') (Real.exp_pos _).le (by positivity)).trans hm'
theorem fundamental : ∃ n : ℕ, 0 < n ∧ ∀ (z : ℝ) (P : Finset ℕ), 1 < z → Primes P z →
    ∃ l u, Bracket P (z^n) l u := by
  obtain ⟨n,hn,h⟩ := precise (by norm_num : (0:ℝ) < 1/2)
  refine ⟨n,hn,?_⟩
  intro z P hz hp
  obtain ⟨l,u,hu,hv,ht,he⟩ := h z P hz hp
  exact ⟨l,u,hu,hv,ht,fun a ha => (he a ha).trans_eq (by ring)⟩
end GLPrime.Mass.Brun
end
end

-- PrimeMass.Weighted
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Brun
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
def hit (n p : ℕ) : ℝ := if p ∣ n then 1 else 0
def count (S : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ) (d : ℕ) :=
  ∑ i ∈ S with d ∣ f i, w i
def sift (S : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ) (P : Finset ℕ) :=
  ∑ i ∈ S with ∀ p ∈ P, ¬ p ∣ f i, w i
def Level (z R : ℝ) := ∀ (P : Finset ℕ), Primes P z → ∃ l u, Bracket P R l u
variable {S : Finset ℕ} {w α : ℕ → ℝ} {f : ℕ → ℕ} {F : Finset (Finset ℕ)}
lemma hit_prod (hp : ∀ p ∈ D, p.Prime) (n : ℕ) :
    (∏ p ∈ D, hit n p) = if (∏ p ∈ D, p) ∣ n then 1 else 0 := by
  split
  next hd => exact prod_eq_one fun p h => ite_eq_left (dvd_trans (dvd_prod_of_mem _ h) hd)
  next hn =>
    obtain ⟨p,h,hp⟩ : ∃ p ∈ D, ¬ p ∣ n := by
      by_contra! hh
      exact hn (prod_primes_dvd _ (fun p h => (hp p h).prime) hh)
    exact prod_eq_zero h (ite_eq_right hp)
lemma card_bound (hp : Primes P z) (hr : 0 ≤ R)
    (hf : ∀ D ∈ F, D ⊆ P ∧ ((∏ p ∈ D, p : ℕ):ℝ) ≤ R) : (F.card:ℝ) ≤ R := by
  have hprime D (hd : D ∈ F) p (h : p ∈ D) := (hp p ((hf D hd).1 h)).1
  refine le_trans ?_ (Nat.floor_le hr)
  norm_cast
  have hcard := card_le_card_of_injOn (fun D : Finset ℕ => ∏ p ∈ D, p)
    (s := F) (t := Icc 1 ⌊R⌋₊)
    (fun D h => mem_Icc.mpr ⟨prod_pos fun p H => (hprime D h p H).pos,
      Nat.le_floor (hf D h).2⟩) (by
        intro D hD E hE he
        exact (Nat.primeFactors_prod (hprime D hD)).symm.trans
          ((congrArg Nat.primeFactors he).trans (Nat.primeFactors_prod (hprime E hE))))
  simpa using hcard
lemma expansion (hp : Primes P z) (hf : ∀ D ∈ F, D ⊆ P) :
    (∑ i ∈ S, w i * value F (hit (f i))) =
      ∑ D ∈ F, (-1:ℝ)^D.card * count S w f (∏ p ∈ D, p) := by
  simp only [value, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun D hD => ?_
  rw [count,sum_filter,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hit_prod (fun p h => (hp p (hf D hD h)).1)]
  split <;> ring
lemma sift_eq : sift S w f P = ∑ i ∈ S, w i * prod P (hit (f i)) := by
  rw [sift,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  next h =>
    have he : prod P (hit (f i)) = 1 :=
      prod_eq_one fun p H => by simp [hit,h p H]
    rw [he,mul_one]
  next h =>
    push Not at h
    obtain ⟨p,H,he⟩ := h
    rw [show prod P (hit (f i)) = 0 from prod_eq_zero H (by simp [hit,he]),mul_zero]
def Data (S : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ) (P : Finset ℕ)
    (α : ℕ → ℝ) (B R E : ℝ) : Prop :=
  ∀ d : ℕ, Squarefree d → d.primeFactors ⊆ P → (d:ℝ) ≤ R →
    |count S w f d - B * ∏ p ∈ d.primeFactors, α p| ≤ E
lemma estimate (hp : Primes P z) (hr : 0 ≤ R) (he : 0 ≤ E)
    (hd : Data S w f P α B R E)
    (hf : ∀ D ∈ F, D ⊆ P ∧ ((∏ p ∈ D, p : ℕ):ℝ) ≤ R) :
    |(∑ i ∈ S, w i * value F (hit (f i))) - B * value F α| ≤ R * E := by
  rw [expansion hp (fun D h => (hf D h).1),value,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => E) ?_).trans ?_
  · intro D h
    have ht := Nat.primeFactors_prod (s := D) (fun p H => (hp p ((hf D h).1 H)).1)
    have hs : Squarefree (∏ p ∈ D, p) := by
      simpa only [ht] using Nat.squarefree_prod_primeFactors (∏ p ∈ D, p)
    have hh := hd _ hs (by simpa only [ht] using (hf D h).1) (hf D h).2
    rw [ht] at hh
    rw [mul_left_comm B,← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact hh
  · simpa using mul_le_mul_of_nonneg_right (card_bound hp hr hf) he
theorem weighted (hp : Primes P z) (hr : 0 ≤ R) (he : 0 ≤ E) (hb : 0 ≤ B)
    (hl : Level z R) (hw : ∀ i ∈ S, 0 ≤ w i) (ha : Local P α)
    (hd : Data S w f P α B R E) :
    B * prod P α / 2 - R * E ≤ sift S w f P ∧
      sift S w f P ≤ 2 * B * prod P α + R * E := by
  obtain ⟨l,u,hu,hs,ht,hg⟩ := hl P hp
  have h0 (p) (H : p ∈ P) : 0 ≤ α p ∧ α p ≤ 1 :=
    ⟨(ha p H).1,by linarith [(half hp ha p H).2]⟩
  obtain ⟨ha₁,ha₂⟩ := ht α h0
  have hi (i) := ht (hit (f i)) (by intro p _; unfold hit; split <;> norm_num)
  have hc := hg α ha
  have hv : 0 ≤ prod P α := prod_nonneg (fun p H => sub_nonneg.mpr (h0 p H).2)
  rw [sift_eq]
  constructor
  · refine le_trans ?_ (sum_le_sum (s := S) fun i H =>
      mul_le_mul_of_nonneg_left (hi i).1 (hw i H))
    linarith only [(abs_le.mp (estimate hp hr he hd hs)).1,
      mul_le_mul_of_nonneg_left (show prod P α / 2 ≤ value l α by linarith) hb]
  · refine (sum_le_sum (fun i H => mul_le_mul_of_nonneg_left (hi i).2 (hw i H))).trans ?_
    linarith only [(abs_le.mp (estimate hp hr he hd (F := u) (fun D H => hs D (hu H)))).2,
      mul_le_mul_of_nonneg_left (show value u α ≤ 2 * prod P α by linarith) hb]
end GLPrime.Mass.Brun
end
end

-- PrimeMass.Roots
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Two
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
def root (r : ℕ) {d : ℕ} (x : ZMod d) := x * (r*x-2) = 0
def roots (r d : ℕ) [NeZero d] := (univ : Finset (ZMod d)).filter (root r)
def rho (r p : ℕ) : ℝ := (if p ∣ r then 1 else 2) / (p:ℝ)
lemma crt (r : ℕ) (h : a.Coprime b) [NeZero a] [NeZero b] :
    (roots r (a*b)).card = (roots r a).card * (roots r b).card := by
  rw [← card_product]
  refine card_equiv (ZMod.chineseRemainder h).toEquiv ?_
  intro x
  simp only [roots,mem_filter,mem_univ,true_and,mem_product,root,RingEquiv.toEquiv_eq_coe,
    RingEquiv.coe_toEquiv]
  rw [← (ZMod.chineseRemainder h).injective.eq_iff]
  simp [Prod.ext_iff,show (2:ZMod (a*b)) = 1+1 by norm_num]
  norm_num
lemma prime (r : ℕ) (hp : p.Prime) (hl : 2 < p) [NeZero p] :
    ((roots r p).card:ℝ) = if p ∣ r then 1 else 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ht : (2:ZMod p) ≠ 0 := by
    have : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) hl
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp this
  split
  next hd =>
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have he : roots r p = {0} := by
      ext x
      simp [roots,root,mul_eq_zero,hh,ht]
    simp [he]
  next hn =>
    have hh := mt (ZMod.natCast_eq_zero_iff _ _).mp hn
    have he : roots r p = {0, (2:ZMod p) / r} := by
      ext x
      simp only [roots,root,mem_filter,mem_univ,true_and,mem_insert,mem_singleton,
        mul_eq_zero,sub_eq_zero,eq_div_iff hh,mul_comm (r:ZMod p)]
    have hd := div_ne_zero ht hh
    rw [he,card_insert_of_notMem (by simpa only [mem_singleton] using hd.symm)]
    norm_num
def nr (r d : ℕ) : ℝ :=
  if h : d = 0 then 0 else have : NeZero d := ⟨h⟩; (roots r d).card
lemma nr_eq (r d : ℕ) [NeZero d] : nr r d = ((roots r d).card : ℝ) := by
  simp [nr,NeZero.ne d]
lemma density (r : ℕ) (h : ∀ p ∈ D, p.Prime ∧ 2 < p)
    :
    nr r (∏ p ∈ D, p) / (∏ p ∈ D, (p:ℝ)) = ∏ p ∈ D, rho r p := by
  induction D using Finset.induction_on with
  | empty =>
    have ht : roots r 1 = univ := by
      ext x
      simp [roots,root,Subsingleton.elim x (0:ZMod 1)]
    simp [nr_eq,ht]
  | @insert p D hp ih =>
    obtain ⟨hpr,hl⟩ := h p (mem_insert_self _ _)
    have hd (q) (hq : q ∈ D) := h q (mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ D, q) := Nat.coprime_prod_right_iff.mpr fun q H =>
      (Nat.coprime_primes hpr (hd q H).1).mpr (by rintro rfl; exact hp H)
    let _ : NeZero p := ⟨hpr.ne_zero⟩
    let _ : NeZero (∏ q ∈ D, q) := ⟨(prod_pos fun q H => (hd q H).1.pos).ne'⟩
    rw [prod_insert hp,prod_insert hp,prod_insert hp,nr_eq,crt _ hc,Nat.cast_mul,
      mul_div_mul_comm,prime _ hpr hl,← nr_eq,ih hd]
    rfl
def polynomial (r n : ℕ) := (n+2) * (r*(n+2)-2)
lemma dvd_iff (hr : 0 < r) (d n : ℕ) : d ∣ polynomial r n ↔ root r (n+2 : ZMod d) := by
  have hg : 2 ≤ r*(n+2) := by nlinarith
  rw [← ZMod.natCast_eq_zero_iff,polynomial,Nat.cast_mul,Nat.cast_sub hg,root]
  push_cast
  rfl
end GLPrime.Mass.Two
end
end

-- PrimeMass.Periodic
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Two
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
def atom (r d n : ℕ) : ℝ := if d ∣ polynomial r n then 1 else 0
lemma full (hr : 0 < r) (hd : 0 < d) : (∑ i ∈ range d, atom r d i) = nr r d := by
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [nr_eq]
  unfold atom
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  refine card_bij' (fun i _ => (i+2:ZMod d)) (fun x _ => (x-2).val) ?_ ?_ ?_ ?_
  · intro i H
    exact mem_filter.mpr ⟨mem_univ _,(dvd_iff hr d i).mp (mem_filter.mp H).2⟩
  · intro x H
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
    rw [dvd_iff hr,ZMod.natCast_zmod_val,sub_add_cancel]
    exact (mem_filter.mp H).2
  · intro i H
    rw [add_sub_cancel_right,ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp H).1)]
  · intro x _
    rw [ZMod.natCast_zmod_val,sub_add_cancel]
lemma shift (hr : 0 < r) (d j i : ℕ) :
    atom r d (d*j+i) = atom r d i := by
  simp only [atom,dvd_iff hr,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
lemma blocks (hr : 0 < r) (hd : 0 < d) (j : ℕ) :
    (∑ i ∈ range (d*j), atom r d i) = j * nr r d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [shift hr,full hr hd,Nat.cast_succ,add_mul,one_mul]
lemma range_bound (r d n : ℕ) : 0 ≤ (∑ i ∈ range n, atom r d i) ∧
    (∑ i ∈ range n, atom r d i) ≤ n := by
  constructor
  · exact sum_nonneg fun i _ => by unfold atom; split <;> norm_num
  · simpa using sum_le_sum (s := range n) (g := fun _ => (1:ℝ)) (f := atom r d)
      (fun i _ => by unfold atom; split <;> norm_num)
lemma error (hr : 0 < r) (hd : 0 < d) (n : ℕ) :
    |Brun.count (range n) (fun _ => 1) (polynomial r) d - n * (nr r d / d)| ≤ d := by
  let j := n/d
  let l := n % d
  have he : n = d*j+l := by rw [add_comm]; exact (Nat.mod_add_div n d).symm
  have hv : (l:ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt n hd).le
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hs := range_bound r d d
  rw [full hr hd] at hs
  have hp : 0 ≤ nr r d / d ∧ nr r d / d ≤ 1 :=
    ⟨div_nonneg hs.1 hd'.le,(div_le_one hd').mpr hs.2⟩
  rw [Brun.count,sum_filter]
  change |(∑ i ∈ range n, atom r d i) - _| ≤ _
  rw [he,sum_range_add,blocks hr hd,Nat.cast_add,Nat.cast_mul,add_mul,
    show (d:ℝ)*j*(nr r d / d) = (j:ℝ)*nr r d by field_simp, add_sub_add_left_eq_sub]
  simp only [shift hr]
  obtain ⟨h₁,h₂⟩ := range_bound r d l
  exact abs_le.mpr ⟨by linarith [mul_le_of_le_one_right (Nat.cast_nonneg l : (0:ℝ) ≤ l) hp.2],
    by linarith [mul_nonneg (Nat.cast_nonneg l) hp.1]⟩
lemma data (hr : 0 < r) (hp : Brun.Primes P z) (n : ℕ) (R : ℝ) :
    Brun.Data (range n) (fun _ => 1) (polynomial r) P (rho r) n R R := by
  intro d hd hs hR
  have he := density r (D := d.primeFactors) fun p H =>
    ⟨(hp p (hs H)).1,lt_of_lt_of_le (by norm_num) (hp p (hs H)).2.1⟩
  rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd] at he
  rw [← he]
  exact (error hr (Nat.pos_of_ne_zero hd.ne_zero) n).trans hR
lemma local_rho (r : ℕ) (hp : Brun.Primes P z) : Brun.Local P (rho r) := by
  intro p h
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast (hp p h).2.1
  exact ⟨by unfold rho; split <;> positivity,
    div_le_div₀ (by norm_num) (by split <;> norm_num) (by linarith) (by linarith)⟩
end GLPrime.Mass.Two
end
end

-- PrimeMass.Products
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
open OGP.Model OGP.Gain.Pairs
def tail (y : ℝ) (m : ℕ) := (primes y).filter fun p => m < p
lemma mem_tail (hy : 0 ≤ y) : p ∈ tail y M ↔ p.Prime ∧ (p:ℝ) ≤ y ∧ M < p := by
  simp only [tail,mem_filter,mem_primes hy,and_assoc]
lemma primes_tail (hy : 1 < y) : Brun.Primes (tail y 4) (y^2) := by
  intro p h
  obtain ⟨hp,h₁,h₂⟩ := (mem_tail (by linarith : 0 ≤ y)).mp h
  exact ⟨hp,h₂,h₁.trans_lt (by nlinarith)⟩
lemma cut (y : ℝ) (M : ℕ) {f : ℕ → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ primes y, f p ≤ ∑ p ∈ range (M+1), f p + ∑ p ∈ tail y M, f p := by
  rw [add_comm]
  refine (sum_filter_add_sum_filter_not (primes y) (fun p => M < p) f).symm.le.trans ?_
  refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => hf p)
  intro p h
  exact mem_range.mpr (Nat.lt_succ_iff.mpr (le_of_not_gt (mem_filter.mp h).2))
def pole (p : ℕ) : ℝ := 1-1/(p:ℝ)
lemma pole_pos (h : p.Prime) : 0 < pole p := by
  have ht : (1:ℝ) < p := by exact_mod_cast h.one_lt
  unfold pole
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr ht)
lemma pole_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop, (∏ p ∈ tail y 4, pole p) ≤ C / log y := by
  obtain ⟨C,_,hc⟩ := plain_mertens
  let A := C + ∑ p ∈ range 5, 1/(p:ℝ)
  refine ⟨exp A,Real.exp_pos _,?_⟩
  filter_upwards [hc,Real.tendsto_log_atTop.eventually_gt_atTop 0] with y hy hl
  have hp (p) (H : p ∈ tail y 4) := pole_pos (primeSet_primes _ _ (mem_filter.mp H).1)
  rw [← Real.log_le_log_iff (prod_pos hp) (by positivity),
    Real.log_prod (fun p H => (hp p H).ne'),Real.log_div (Real.exp_pos _).ne' hl.ne',
    Real.log_exp]
  refine le_trans (b := ∑ p ∈ tail y 4, -(1/(p:ℝ))) (sum_le_sum (fun p H => ?_)) ?_
  · exact (Real.log_le_sub_one_of_pos (hp p H)).trans_eq (by unfold pole;ring)
  rw [sum_neg_distrib]
  unfold A
  have ht := cut y 4 (f := fun p => 1/(p:ℝ)) (fun _ => by positivity)
  simp only [unionMass,plain,center] at hy
  linarith only [ht,(abs_le.mp hy).1]
lemma phi_prod (r : ℕ) : (r.totient:ℝ) = r * ∏ p ∈ r.primeFactors, pole p := by
  have h := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors r)
  simpa [pole] using h
lemma phi_trim (hr : 0 < r) (P : Finset ℕ) (hp : PrimeSet P) :
    (r.totient:ℝ) ≤ r * ∏ p ∈ P, if p ∣ r then pole p else 1 := by
  rw [phi_prod,← prod_filter]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
  have hs : P.filter (fun p => p ∣ r) ⊆ r.primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2,hr.ne'⟩
  refine prod_le_prod_of_subset_of_le_one₀ hs
    (fun p H => (pole_pos (Nat.prime_of_mem_primeFactors H)).le) ?_
  intro p H _
  exact sub_le_self _ (show 0 ≤ 1/(p:ℝ) by positivity)
lemma singular (hr : 0 < r) (hp : Brun.Primes P z) :
    Brun.prod P (Two.rho r) ≤ (r:ℝ) / r.totient * (∏ p ∈ P, pole p)^2 := by
  have ht : (0:ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  have hv : 0 ≤ Brun.prod P (Two.rho r) := prod_nonneg fun p H =>
    sub_nonneg.mpr (by linarith [(Brun.half hp (Two.local_rho r hp) p H).2])
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  refine (mul_le_mul_of_nonneg_left (phi_trim hr P fun p H => (hp p H).1) hv).trans ?_
  rw [mul_left_comm,Brun.prod,← prod_mul_distrib,← prod_pow]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (Nat.cast_nonneg _)
  · intro p H
    refine mul_nonneg (sub_nonneg.mpr ?_) ?_
    · linarith [(Brun.half hp (Two.local_rho r hp) p H).2]
    · split
      · exact (pole_pos (hp p H).1).le
      · exact zero_le_one
  · intro p H
    unfold Two.rho pole
    split
    · exact (sq _).symm.le
    · rw [mul_one,show (2:ℝ)/p=2*(1/p) by ring]
      nlinarith [sq_nonneg (1/(p:ℝ))]
end GLPrime.Mass
end
end

-- PrimeMass.Upper
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
def Rough (w : ℝ) (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → w < (p:ℝ)
lemma power_level {δ : ℝ} (hd : 0 < δ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      ∀ y : ℝ, 1 < y → Brun.Level ((y^η)^2) (y^δ) := by
  obtain ⟨n,hn,hs⟩ := Brun.fundamental
  have ht : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨δ/(2*n),by positivity,?_⟩
  intro η he he' y hy P hp
  have hx := zero_lt_one.trans hy
  have hY := Real.one_lt_rpow hy he
  have hy' : 1 < (y^η)^2 := by nlinarith
  obtain ⟨l,u,hu,hL,hh⟩ := hs _ _ hy' hp
  refine ⟨l,u,hu,fun D H => ⟨(hL D H).1,(hL D H).2.trans ?_⟩,hh⟩
  rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le]
  apply Real.rpow_le_rpow_of_exponent_le hy.le
  push_cast
  rw [mul_assoc]
  exact (le_div_iff₀ (by positivity : (0:ℝ)<2*n)).mp he'
lemma fourth_log : ∀ᶠ X : ℝ in atTop, log X ≤ X^(1/4:ℝ) := by
  filter_upwards [(isLittleO_log_rpow_atTop (r := 1/4)
    (by norm_num : (0:ℝ)<1/4)).bound one_pos,eventually_ge_atTop (1:ℝ)] with X he hx
  have ht := zero_lt_one.trans_le hx
  simpa [Real.norm_of_nonneg (Real.log_nonneg hx),Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    using he
lemma fourth_error (hX : 1 < X) (h : log X ≤ X^(1/4:ℝ)) :
    X^(1/4:ℝ) * X^(1/4:ℝ) ≤ X / log X ^ 2 := by
  have hl := Real.log_pos hX
  have hx := zero_lt_one.trans hX
  rw [le_div_iff₀ (by positivity),← sq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le h 2) (sq_nonneg _)).trans ?_
  rw [← pow_add,← Real.rpow_mul_natCast hx.le]
  norm_num
namespace Two
def pairs (w Y : ℝ) (r : ℕ) :=
  (Icc 2 ⌊Y⌋₊).filter fun n => Rough w n ∧ Rough w (r*n-2)
lemma pairs_le (hy : 0 ≤ y) (hw : y ≤ x) (Y : ℝ) (r : ℕ) :
    ((pairs x Y r).card:ℝ) ≤
      Brun.sift (range ⌊Y⌋₊) (fun _ => 1) (polynomial r) (tail y 4) := by
  rw [Brun.sift,sum_const,nsmul_eq_mul,mul_one,Nat.cast_le]
  apply card_le_card_of_injOn (fun n => n-2)
  · intro i h
    obtain ⟨hi,ha,hb⟩ := mem_filter.mp h
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (show i-2 < ⌊Y⌋₊ by omega),?_⟩
    intro p H
    obtain ⟨hp,hp',_⟩ := (mem_tail hy).mp H
    rw [polynomial,Nat.sub_add_cancel h1,hp.dvd_mul]
    exact fun hd => (hp'.trans hw).not_gt (hd.elim (ha p hp) (hb p hp))
  · intro i hi j hj he
    have h1 := (mem_Icc.mp (mem_filter.mp hi).1).1
    have h2 := (mem_Icc.mp (mem_filter.mp hj).1).1
    change i-2=j-2 at he
    omega
lemma simplify (hr : 0 < r) (hy : 1 < y) {η : ℝ} (he : 0 < η)
    (hc : 0 < C) :
    2*y*(r/r.totient*(C/log (y^η))^2) + y / log y ^ 2 ≤
    (2*(C/η)^2+1)*(r/r.totient)*y / log y ^ 2 := by
  have ht : (0:ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  have hl := Real.log_pos hy
  have hu : 1 ≤ (r:ℝ)/r.totient := (one_le_div ht).mpr (by exact_mod_cast Nat.totient_le r)
  have hy0 := zero_lt_one.trans hy
  rw [Real.log_rpow hy0]
  conv_rhs => rw [add_mul, one_mul,add_mul,add_div]
  apply add_le_add
  · apply le_of_eq
    field_simp
  · exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hy0.le hu) (by positivity)
theorem upper (δ : ℝ) (hd : 0 < δ) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ δ ∧ 0 < C ∧ ∀ᶠ Y : ℝ in atTop, ∀ r : ℕ, 0 < r →
      ∀ w : ℝ, Y^η ≤ w →
        ((pairs w Y r).card:ℝ) ≤ C * (r/r.totient) * Y / log Y ^ 2 := by
  obtain ⟨u,hu,h⟩ := power_level (by norm_num : (0:ℝ)<1/4)
  let η := min δ u
  have he := lt_min hd hu
  obtain ⟨C,hC,hc⟩ := pole_bound
  refine ⟨η,2*(C/η)^2+1,he,min_le_left _ _,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop he).eventually hc,
    fourth_log] with Y hy hP hL r hr w hw
  have hy0 := zero_lt_one.trans hy
  have hw' := Real.one_lt_rpow hy he
  have hp := primes_tail hw'
  have hv : 0 ≤ ∏ p ∈ tail (Y^η) 4, pole p :=
    prod_nonneg fun p H => (pole_pos (hp p H).1).le
  have ht := Brun.weighted hp (R := Y^(1/4:ℝ)) (by positivity) (by positivity)
    (Nat.cast_nonneg ⌊Y⌋₊) (h η he (min_le_right _ _) Y hy)
    (fun _ _ => zero_le_one) (local_rho r hp) (data hr hp _ _)
  refine (pairs_le (by positivity) hw Y r).trans (ht.2.trans ?_)
  refine le_trans ?_ (simplify hr hy he hC)
  refine add_le_add ?_ (fourth_error hy hL)
  refine mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le hy0.le) (by norm_num))
    ((singular hr hp).trans ?_) ?_ (by positivity)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv hP 2) (by positivity)
  · exact prod_nonneg fun p H => sub_nonneg.mpr
      (by linarith [(Brun.half hp (local_rho r hp) p H).2])
end Two
end GLPrime.Mass
end
end

-- PrimeMass.Window
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
def window (X : ℝ) := (Ioc ⌊X/2⌋₊ ⌊X⌋₊).filter Nat.Prime
def co (r p : ℕ) := (p+2)/r
def base (f : ℕ) (X : ℝ) (r : ℕ) := (window X).filter fun p => f ∣ p+1 ∧ r ∣ p+2
def rough (f : ℕ) (X w : ℝ) (r : ℕ) := (base f X r).filter fun p => Rough w (co r p)
def unitSize (X : ℝ) (r : ℕ) := X / (r.totient * log X)
def zone (X : ℝ) (r : ℕ) := 2*X/r
def portion (X : ℝ) (r : ℕ) := X/(2*r)
lemma unit_pos (hx : 1 < X) (hr : 0 < r) : 0 < unitSize X r :=
  div_pos (zero_lt_one.trans hx) (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)) (Real.log_pos hx))
lemma co_spec (hd : r ∣ p+2) : r * co r p = p+2 := Nat.mul_div_cancel' hd
lemma co_pos (hd : r ∣ p+2) : 0 < co r p :=
  Nat.pos_of_ne_zero (fun he => by have := co_spec hd; rw [he,mul_zero] at this;omega)
lemma co_inj (h : r ∣ p+2) (h' : r ∣ q+2) (he : co r p = co r q) : p = q := by
  have hh := co_spec h
  rw [he,co_spec h'] at hh
  omega
lemma window_spec (hx : 0 ≤ X) (hp : p ∈ window X) :
    p.Prime ∧ X/2 < (p:ℝ) ∧ (p:ℝ) ≤ X := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Ioc.mp h₁
  exact ⟨h₂,(Nat.floor_lt (by positivity : 0 ≤ X/2)).mp ha,(Nat.le_floor_iff hx).mp hb⟩
lemma log_bounds (hx : 0 ≤ X) (hp : p ∈ window X) :
    0 ≤ log p ∧ log p ≤ log X := by
  obtain ⟨h,_,hl⟩ := window_spec hx hp
  exact ⟨Real.log_nonneg (by exact_mod_cast h.one_le),Real.log_le_log (Nat.cast_pos.mpr h.pos) hl⟩
lemma co_bounds (hx : 2 ≤ X) (hr : 0 < r) (hp : p ∈ window X) (hd : r ∣ p+2) :
    portion X r ≤ co r p ∧ (co r p:ℝ) ≤ zone X r := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have ht := congrArg (fun n : ℕ => (n:ℝ)) (co_spec hd)
  push_cast at ht
  obtain ⟨_,ha,hb⟩ := window_spec (by linarith) hp
  rw [portion,zone,div_le_iff₀ (by positivity),le_div_iff₀ hr']
  constructor <;> linarith
lemma zone_upper (hx : 2 ≤ X) (hr : 0 < r) : zone X r ≤ X^2 := by
  have ht : (1:ℝ) ≤ r := by exact_mod_cast hr
  exact (div_le_self (by linarith : (0:ℝ) ≤ 2*X) ht).trans (by nlinarith)
lemma large_part :
    ∀ᶠ X : ℝ in atTop, ∀ r : ℕ, 0 < r → (r:ℝ) ≤ X^(1/4:ℝ) →
      X^(1/2:ℝ) ≤ portion X r := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).eventually_ge_atTop 2] with X hx h r hr ht
  have hx' := zero_lt_one.trans hx
  rw [portion,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h ht (by positivity)
    (by positivity)) (by positivity : 0 ≤ X^(1/2:ℝ))).trans ?_
  rw [← Real.rpow_add hx',← Real.rpow_add hx']
  norm_num
lemma window_large : ∀ᶠ X : ℝ in atTop, ∀ p ∈ window X, X^(1/2:ℝ) < (p:ℝ) := by
  filter_upwards [eventually_gt_atTop 4] with X h p hp
  have hx : 0 ≤ X := by linarith
  refine lt_trans ?_ (window_spec hx hp).2.1
  rw [← Real.sqrt_eq_rpow,Real.sqrt_lt hx (by linarith)]
  nlinarith
lemma Rough.of_dvd (h : Rough y n) (hd : d ∣ n) : Rough y d :=
  fun p hp h' => h p hp (dvd_trans h' hd)
lemma Rough.large (h : Rough y n) (hn : 0 < n) (h₁ : n ≠ 1) : y < (n:ℝ) := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁
  exact (h p hp hd).trans_le (Nat.cast_le.mpr (Nat.le_of_dvd hn hd))
lemma prime_rough (hp : p.Prime) (hy : y < (p:ℝ)) : Rough y p := by
  intro q hq hd
  rwa [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd]
end GLPrime.Mass
end
end

-- PrimeMass.Fragment
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
def fragment (X w : ℝ) (r : ℕ) :=
  (window X).filter fun p => r ∣ p+2 ∧ w ≤ co r p ∧ Rough w (co r p)
def amount (S : Finset ℕ) := ∑ p ∈ S, log p
lemma amount_le {S : Finset ℕ} (hx : 0 ≤ X) (hs : S ⊆ window X) :
    amount S ≤ S.card * log X := by
  simpa [amount] using
    (sum_le_sum (s := S) (f := fun p : ℕ => log p) (g := fun _ => log X)
      (fun p h => (log_bounds hx (hs h)).2))
lemma amount_mono {S U : Finset ℕ} (hs : S ⊆ U) : amount S ≤ amount U :=
  sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
    Real.log_natCast_nonneg _
lemma fragment_card (hx : 2 ≤ X) (hr : 0 < r) (hw : 1 < w)
    (h : ∀ p ∈ window X, w < (p:ℝ)) :
    (fragment X w r).card ≤ (Two.pairs w (zone X r) r).card := by
  apply card_le_card_of_injOn (co r)
  · intro p h₁
    obtain ⟨hp,hd,h₂,h₃⟩ := mem_filter.mp h₁
    have hh : 1 < co r p := by exact_mod_cast hw.trans_le h₂
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hh,Nat.le_floor (co_bounds hx hr hp hd).2⟩,h₃,?_⟩
    rw [co_spec hd,Nat.add_sub_cancel]
    exact prime_rough (mem_filter.mp hp).2 (h p hp)
  · intro p hp q hq he
    exact co_inj (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1 he
lemma zone_error (hx : 1 < X) (hr : 0 < r) (hθ : 0 < θ) (hc : 0 < C)
    (h : X^θ ≤ zone X r) :
    C * (r/r.totient) * zone X r / log (zone X r)^2 * log X ≤
      (2*C/θ^2) * unitSize X r := by
  have hx' := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hg : θ * log X ≤ log (zone X r) := by
    rw [← Real.log_rpow hx']
    exact Real.log_le_log (by positivity) h
  have h₀ : 0 < zone X r := lt_of_lt_of_le (by positivity) h
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
    (by positivity : 0 ≤ C * (r/r.totient) * zone X r) (by positivity)
    (pow_le_pow_left₀ (by positivity) hg 2)) hl.le).trans ?_
  have ht : (0:ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr
  unfold zone unitSize
  apply le_of_eq
  field_simp
theorem fragment_bound (hθ : 0 < θ) (hθ' : θ ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ r : ℕ, 0 < r →
      amount (fragment X (X^θ) r) ≤ C * unitSize X r := by
  obtain ⟨η,C,hη,hη',hC,h⟩ := Two.upper (θ/2) (by positivity)
  obtain ⟨M,hm⟩ := eventually_atTop.1 h
  refine ⟨2*C/θ^2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,(tendsto_rpow_atTop hθ).eventually_ge_atTop M,
    window_large] with X hx hM hw r hr
  have hx' : 1 < X := by linarith
  have hx₀ := zero_lt_one.trans hx'
  by_cases hn : (fragment X (X^θ) r).Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨h₁,h₂,h₃,_⟩ := mem_filter.mp hp
    have hy := h₃.trans (co_bounds hx hr h₁ h₂).2
    have h4 : zone X r ^ η ≤ X^θ := by
      refine (Real.rpow_le_rpow (lt_of_lt_of_le (by positivity) hy).le
        (zone_upper hx hr) hη.le).trans ?_
      rw [← Real.rpow_natCast_mul hx₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hx'.le (by push_cast; linarith)
    refine (amount_le hx₀.le (filter_subset _ _)).trans ?_
    refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (fragment_card hx hr
      (Real.one_lt_rpow hx' hθ) (fun p H => lt_of_le_of_lt
        (Real.rpow_le_rpow_of_exponent_le hx'.le hθ') (hw p H)))).trans
      (hm _ (hM.trans hy) r hr _ h4)) (Real.log_pos hx').le).trans ?_
    exact zone_error hx' hr hθ hC hy
  · rw [not_nonempty_iff_eq_empty.mp hn,amount,sum_empty]
    exact mul_nonneg (by positivity) (unit_pos hx' hr).le
lemma unit_mul (hx : 1 < X) (hr : 0 < r) (hq : q.Prime) :
    unitSize X (r*q) ≤ 2/q * unitSize X r := by
  have hg : (r.totient:ℝ) * q ≤ 2 * (r*q).totient := by
    have ht := Nat.totient_super_multiplicative r q
    rw [Nat.totient_prime hq] at ht
    exact_mod_cast (show r.totient*q ≤ 2*(r*q).totient by
      nlinarith [Nat.mul_le_mul_left r.totient (show q ≤ 2*(q-1) by have := hq.two_le; omega)])
  have hl := Real.log_pos hx
  have hx₀ := zero_lt_one.trans hx
  have hq' := hq.pos
  have ht := Nat.totient_pos.mpr hr
  have hu := Nat.totient_pos.mpr (Nat.mul_pos hr hq.pos)
  rw [unitSize,unitSize,div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hg (mul_pos hx₀ hl).le]
end GLPrime.Mass
end
end

-- PrimeMass.Squares
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
lemma amount_cover_any {ι : Type*} {S : Finset ℕ} {I : Finset ι} {U : ι → Finset ℕ}
    (hs : ∀ p ∈ S, ∃ q ∈ I, p ∈ U q) : amount S ≤ ∑ q ∈ I, amount (U q) := by
  calc
    amount S ≤ ∑ p ∈ S, ∑ q ∈ I, if p ∈ U q then log p else 0 := by
      refine sum_le_sum fun p H => ?_
      obtain ⟨q,hq,hp⟩ := hs p H
      exact le_trans (ite_eq_left_iff.mpr (fun h => (h hp).elim)).symm.le
        (single_le_sum (f := fun i => if p ∈ U i then log p else 0)
          (fun _ _ => by split; exact Real.log_natCast_nonneg _; exact le_rfl) hq)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun q _ => ?_
      rw [← sum_filter]
      exact amount_mono fun p H => (mem_filter.mp H).2
lemma amount_cover {S I : Finset ℕ} {U : ℕ → Finset ℕ}
    (hs : ∀ p ∈ S, ∃ q ∈ I, p ∈ U q) : amount S ≤ ∑ q ∈ I, amount (U q) :=
  amount_cover_any hs
def repeatAt (X : ℝ) (r q : ℕ) :=
  (window X).filter fun p => r ∣ p+2 ∧ q*q ∣ co r p
lemma repeat_bound (hx : 2 ≤ X) (hr : 0 < r) (hq : 0 < q) :
    amount (repeatAt X r q) ≤ zone X r / (q:ℝ)^2 * log X := by
  have hx' : 0 ≤ X := by linarith
  have hv := Real.log_nonneg (show 1 ≤ X by linarith)
  have hf : (repeatAt X r q).card ≤ (Icc 1 ⌊zone X r / (q:ℝ)^2⌋₊).card := by
    apply card_le_card_of_injOn (fun p => co r p / (q*q))
    · intro p H
      obtain ⟨hp,hd,h⟩ := mem_filter.mp H
      refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (co_pos hd) h) (by positivity),?_⟩
      apply Nat.le_floor
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ (co_bounds hx hr hp hd).2
      rw [sq]
      exact_mod_cast (Nat.div_mul_cancel h).le
    · intro p hp i hi he
      obtain ⟨hrp,hp'⟩ := (mem_filter.mp hp).2
      obtain ⟨hri,hi'⟩ := (mem_filter.mp hi).2
      exact co_inj hrp hri ((Nat.div_mul_cancel hp').symm.trans
        ((congrArg (· * (q*q)) he).trans (Nat.div_mul_cancel hi')))
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at hf
  refine (amount_le hx' (filter_subset _ _)).trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr hf).trans (Nat.floor_le ?_)) hv)
  unfold zone
  positivity
def repeated (f : ℕ) (X w : ℝ) (r : ℕ) :=
  (rough f X w r).filter fun p => ¬Squarefree (co r p)
def zeta := ∑' n : ℕ, 1 / (n:ℝ)^(3/2:ℝ)
lemma zeta_bound (P : Finset ℕ) : (∑ n ∈ P, 1 / (n:ℝ)^(3/2:ℝ)) ≤ zeta :=
  (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<3/2)).sum_le_tsum P
    (fun _ _ => by positivity)
lemma repeats (f : ℕ) (hx : 2 ≤ X) (hw : 0 < w) (hr : 0 < r) :
    amount (repeated f X w r) ≤ (zone X r * log X / √w) * zeta := by
  let I := (range (⌊zone X r⌋₊+1)).filter (fun q : ℕ => w < (q:ℝ))
  have hz : 0 ≤ zone X r := by
    have : 0 ≤ X := by linarith
    unfold zone
    positivity
  have hl := Real.log_nonneg (show 1 ≤ X by linarith)
  refine (amount_cover (I := I) (U := repeatAt X r) ?_).trans ?_
  · intro p H
    obtain ⟨h,hf⟩ := mem_filter.mp H
    obtain ⟨hb,hv⟩ := mem_filter.mp h
    obtain ⟨hp,_,hd⟩ := mem_filter.mp hb
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨q,hq,hh⟩ := hf
    have hqv := dvd_trans (dvd_mul_right q q) hh
    refine ⟨q,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr ?_),hv q hq hqv⟩,
      mem_filter.mpr ⟨hp,hd,hh⟩⟩
    exact (Nat.le_of_dvd (co_pos hd) hqv).trans (Nat.le_floor (co_bounds hx hr hp hd).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (zeta_bound I)
    (by positivity : 0 ≤ zone X r * log X / √w))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  have ht := (mem_filter.mp hq).2
  have hq' : (0:ℝ) < q := hw.trans ht
  refine (repeat_bound hx hr (Nat.cast_pos.mp hq')).trans ?_
  rw [div_mul_eq_mul_div,div_mul_div_comm,mul_one]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.le) (by positivity)).trans ?_
  rw [Real.sqrt_eq_rpow,← Real.rpow_add hq',show (1:ℝ)/2+3/2 = 2 by norm_num]
  norm_num
end GLPrime.Mass
end
end

-- PrimeMass.Discard
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
lemma saving (hδ : 0 < δ) (C : ℝ) (n : ℕ) :
    ∀ᶠ X : ℝ in atTop, C * log X ^ n ≤ X^δ := by
  have ha : 0 < |C|+1 := by positivity
  filter_upwards [eventually_gt_atTop 1,
    (isLittleO_log_rpow_rpow_atTop (n:ℝ) hδ).bound (one_div_pos.mpr ha)] with X hx hv
  have hx' := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  simp only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx'.le _),one_div] at hv
  rw [inv_mul_eq_div,le_div_iff₀ ha] at hv
  exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C] : C ≤ |C|+1)
    (pow_nonneg hl.le n)).trans (by linarith only [hv])
lemma unit_lower (hx : 1 < X) (hr : 0 < r) :
    X / (r * log X) ≤ unitSize X r :=
  div_le_div_of_nonneg_left (zero_lt_one.trans hx).le
    (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hr)) (Real.log_pos hx))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le r) (Real.log_pos hx).le)
lemma small_repeats (hδ : 0 < δ) (hB : 0 ≤ B) (f : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ r : ℕ, 0 < r →
      B * amount (repeated f X (X^δ) r) ≤ unitSize X r := by
  filter_upwards [eventually_ge_atTop 2,saving (half_pos hδ) (2*B*zeta) 2] with X hx hs r hr
  have hx' : 1 < X := by linarith
  have hx₀ := zero_lt_one.trans hx'
  have hl := Real.log_pos hx'
  refine (mul_le_mul_of_nonneg_left (repeats f hx (by positivity) hr) hB).trans ?_
  refine (le_trans ?_ (unit_lower hx' hr))
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul hx₀.le,show δ*(1/2) = δ/2 by ring,zone]
  field_simp
  linarith only [hs]
def single (f : ℕ) (X w : ℝ) (r : ℕ) := (rough f X w r).filter fun p => (co r p).Prime
lemma single_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (r f : ℕ) (w : ℝ), 0 < r →
    (r:ℝ) ≤ X^(1/4:ℝ) → amount (single f X w r) ≤ C * unitSize X r := by
  obtain ⟨C,hC,hc⟩ := fragment_bound (by norm_num : (0:ℝ)<1/4) (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,large_part,eventually_ge_atTop 2] with X h hu hx r f w hr ht
  refine (amount_mono ?_).trans (h r hr)
  intro p H
  obtain ⟨hb,hp⟩ := mem_filter.mp H
  obtain ⟨hw,_,hd⟩ := mem_filter.mp (mem_filter.mp hb).1
  have hv : X^(1/4:ℝ) < (co r p:ℝ) :=
    (Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < X) (by norm_num : (1:ℝ)/4 < 1/2)).trans_le
      ((hu r hr ht).trans (co_bounds hx hr hw hd).1)
  exact mem_filter.mpr ⟨hw,hd,hv.le,prime_rough hp hv⟩
lemma composite_fragment (hp : p ∈ window X) (hd : r ∣ p+2)
    (hc : ¬ (co r p).Prime) (hw : Rough w (co r p)) (hq : q.Prime) (hq' : q ∣ co r p) :
    p ∈ fragment X w (r*q) := by
  have hv : r*q ∣ p+2 := by rw [← co_spec hd]; exact Nat.mul_dvd_mul_left _ hq'
  have he : q * co (r*q) p = co r p := by
    have hr := Nat.pos_of_dvd_of_pos hd (by omega)
    exact Nat.eq_of_mul_eq_mul_left hr (by rw [← mul_assoc,co_spec hv,co_spec hd])
  have hr : Rough w (co (r*q) p) :=
    hw.of_dvd (by rw [← he]; exact dvd_mul_left _ _)
  have hn : co (r*q) p ≠ 1 := fun hh => hc ((by rw [← he,hh,mul_one];exact hq))
  exact mem_filter.mpr ⟨hp,hv,(hr.large (co_pos hv) hn).le,hr⟩
end GLPrime.Mass
end
end

-- PrimeMass.Rough
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
lemma tau_step (hp : p.Prime) (hn : 0 < n) :
    (p*n).divisors.card ≤ 2 * n.divisors.card := by
  have ht : (p*n).divisors ⊆ n.divisors ∪ n.divisors.image (p*·) := by
    intro d h
    obtain ⟨e,he⟩ := (Nat.mem_divisors.mp h).1
    have hd : p ∣ d*e := he ▸ dvd_mul_right _ _
    rcases hp.dvd_mul.mp hd with hd|hd
    · obtain ⟨k,rfl⟩ := hd
      have hk : n = k*e := Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← mul_assoc];exact he)
      exact mem_union_right _ (mem_image.mpr ⟨k,Nat.mem_divisors.mpr
        ⟨⟨e,hk⟩,hn.ne'⟩,rfl⟩)
    · obtain ⟨k,rfl⟩ := hd
      have hk : n = d*k := Nat.eq_of_mul_eq_mul_left hp.pos
        (by rw [mul_left_comm];exact he)
      exact mem_union_left _ (Nat.mem_divisors.mpr ⟨⟨k,hk⟩,hn.ne'⟩)
  exact (card_le_card ht).trans ((card_union_le _ _).trans
    (by rw [two_mul];exact Nat.add_le_add_left card_image_le _))
def Factors (σ : ℕ → Prop) (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → σ p
def Mult (F : ℕ → ℝ) := F 1 = 1 ∧ ∀ n m, 0 < n → 0 < m → n.Coprime m →
  F (n*m) = F n * F m
lemma Factors.of_dvd (h : Factors σ n) (hd : d ∣ n) : Factors σ d :=
  fun p hp hp' => h p hp (dvd_trans hp' hd)
lemma factors_step (hw : 1 < w) (h : Rough w n) (hn : 0 < n) (h' : n ≠ 1)
    (hs : (n:ℝ) ≤ w^(M+1)) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ n = p*m ∧ Rough w m ∧ (m:ℝ) ≤ w^M := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h'
  have ht := h p hp hd
  obtain ⟨m,rfl⟩ := hd
  refine ⟨p,m,hp,Nat.pos_of_mul_pos_left hn,rfl,h.of_dvd (dvd_mul_left _ _),?_⟩
  rw [Nat.cast_mul,pow_succ,mul_comm (w^M)] at hs
  exact le_of_mul_le_mul_left
    ((mul_le_mul_of_nonneg_right ht.le (Nat.cast_nonneg _)).trans hs) (zero_lt_one.trans hw)
lemma tau_bound (hw : 1 < w) (h : Rough w n) (hn : 0 < n) (hs : (n:ℝ) ≤ w^M) :
    n.divisors.card ≤ 2^M := by
  induction M generalizing n with
  | zero =>
    rw [pow_zero] at hs
    have he : n = 1 := le_antisymm (by exact_mod_cast hs) hn
    simp [he]
  | succ M ih =>
    by_cases he : n = 1
    · simp [he,Nat.one_le_pow]
    obtain ⟨p,m,hp,hm,rfl,h₁,h₂⟩ := factors_step hw h hn he hs
    exact (tau_step hp hm).trans (by rw [pow_succ']; exact Nat.mul_le_mul_left _ (ih h₁ hm h₂))
lemma rough_lower {F : ℕ → ℝ} {c : ℝ} (hm : Mult F) (hw : 1 < w)
    (hc : 0 < c) (hc' : c ≤ 1) (h : Rough w n) (hn : 0 < n)
    (hq : Squarefree n) (hs : (n:ℝ) ≤ w^M) (hf : Factors (fun p => c ≤ F p) n) :
    c^M ≤ F n := by
  induction M generalizing n with
  | zero =>
    rw [pow_zero] at hs
    have he : n = 1 := le_antisymm (by exact_mod_cast hs) hn
    rw [he,hm.1,pow_zero]
  | succ M ih =>
    by_cases he : n = 1
    · rw [he,hm.1]
      exact pow_le_one₀ hc.le hc'
    obtain ⟨p,m,hp,ht,rfl,h₁,h₂⟩ := factors_step hw h hn he hs
    have hd := dvd_mul_left m p
    have hh := hf p hp (dvd_mul_right p m)
    rw [hm.2 p m hp.pos ht (Nat.coprime_of_squarefree_mul hq),pow_succ']
    exact mul_le_mul hh (ih h₁ ht (hq.squarefree_of_dvd hd) h₂ (hf.of_dvd hd))
      (by positivity) (hc.le.trans hh)
lemma capacity (hd : 0 < δ) :
    ∃ M : ℕ, ∀ X : ℝ, 2 ≤ X → ∀ r : ℕ, 0 < r → zone X r ≤ (X^δ)^M := by
  obtain ⟨M,hm⟩ := exists_nat_gt (2/δ)
  refine ⟨M,fun X hx r hr => (zone_upper hx hr).trans ?_⟩
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ X),
    ← Real.rpow_natCast X 2]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X)
  push_cast
  exact (div_lt_iff₀' hd).mp hm |>.le
end GLPrime.Mass
end
end

-- PrimeMass.Supply
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
structure Twist (σ : ℕ → Prop) (T : ℕ → ℝ) : Prop where
  nn (n : ℕ) : 0 ≤ T n
  le (n : ℕ) (hn : 0 < n) : T n ≤ n.divisors.card
  support (n : ℕ) (hn : Squarefree n) : ¬ Factors σ n → T n = 0
def Ready (f : ℕ) (σ : ℕ → Prop) (r : ℕ) :=
  0 < r ∧ r.Coprime f ∧ Squarefree r ∧ Factors σ r
def bulk (f : ℕ) (T : ℕ → ℝ) (X w : ℝ) (r : ℕ) :=
  ∑ p ∈ rough f X w r, log p * T (co r p)
def clean (f : ℕ) (σ : ℕ → Prop) (X w : ℝ) (r : ℕ) :=
  (rough f X w r).filter fun p =>
    ¬ (co r p).Prime ∧ Squarefree (co r p) ∧ Factors σ (co r p)
def Lower (f : ℕ) (σ : ℕ → Prop) (T : ℕ → ℝ) :=
  ∃ β A : ℝ, 0 < β ∧ β ≤ 1/4 ∧ 0 < A ∧ ∀ δ : ℝ, 0 < δ → δ ≤ β →
    ∀ᶠ X : ℝ in atTop, ∀ r, Ready f σ r → (r:ℝ) ≤ X^β →
      (A/δ) * unitSize X r ≤ bulk f T X (X^δ) r
def Supply (f : ℕ) (σ : ℕ → Prop) :=
  ∃ β : ℝ, 0 < β ∧ β ≤ 1/4 ∧ ∀ η : ℝ, 0 < η →
    ∃ δ B : ℝ, 0 < δ ∧ δ ≤ η ∧ 0 < B ∧ ∀ᶠ X : ℝ in atTop, ∀ r, Ready f σ r →
    (r:ℝ) ≤ X^β → unitSize X r ≤ B * amount (clean f σ X (X^δ) r)
lemma Twist.prime (ht : Twist σ T) (hp : p.Prime) : T p ≤ 2 := by
  refine (ht.le p hp.pos).trans ?_
  rw [hp.divisors]
  rw [card_insert_of_notMem (by simpa only [mem_singleton] using hp.ne_one.symm)]
  norm_num
lemma Twist.bound (ht : Twist σ T) (f : ℕ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 2 ≤ X → ∀ r : ℕ, 0 < r →
      ∀ p ∈ rough f X (X^δ) r, T (co r p) ≤ B := by
  obtain ⟨M,hm⟩ := capacity hδ
  refine ⟨2^M,by positivity,?_⟩
  intro X hx r hr p hp
  obtain ⟨hb,h⟩ := mem_filter.mp hp
  obtain ⟨h₁,_,hd⟩ := mem_filter.mp hb
  refine (ht.le _ (co_pos hd)).trans ?_
  exact_mod_cast tau_bound (Real.one_lt_rpow (by linarith : 1 < X) hδ) h (co_pos hd)
    ((co_bounds hx hr h₁ hd).2.trans (hm X hx r hr))
lemma Twist.compare (ht : Twist σ T) (hB : 0 < B)
    (hb : ∀ p ∈ rough f X w r, T (co r p) ≤ B) :
    bulk f T X w r ≤ 2 * amount (single f X w r) + B * amount (repeated f X w r)
      + B * amount (clean f σ X w r) := by
  simp only [bulk,amount,single,repeated,clean,sum_filter,mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun p h => ?_
  have hl := Real.log_natCast_nonneg p
  have hh : log p * T (co r p) ≤ B*log p :=
    (mul_le_mul_of_nonneg_left (hb p h) hl).trans_eq (mul_comm _ _)
  by_cases hp : (co r p).Prime
  · simp only [hp,ite_true,not_true_eq_false,false_and,ite_false,mul_zero,add_zero]
    refine (mul_le_mul_of_nonneg_left (ht.prime hp) hl).trans ?_
    rw [mul_comm]
    exact le_add_of_nonneg_right (mul_nonneg hB.le (by split <;> positivity))
  by_cases hq : Squarefree (co r p)
  · by_cases hs : Factors σ (co r p)
    · simpa [hp,hq,hs] using hh
    · simp [hp,hq,hs,ht.support _ hq hs]
  · simpa [hp,hq] using hh
theorem Lower.supply (h : Lower f σ T) (ht : Twist σ T) : Supply f σ := by
  obtain ⟨β,A,hβ,hβ',hA,hl⟩ := h
  obtain ⟨C,hC,hc⟩ := single_bound
  refine ⟨β,hβ,hβ',?_⟩
  intro η hη
  let δ := min β (min η (A/(2*C+2)))
  have hδ : 0 < δ := lt_min hβ (lt_min hη (by positivity))
  have hd : 2*C+2 ≤ A/δ := by
    rw [le_div_iff₀ hδ,mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ)<2*C+2)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨B,hB,hb⟩ := ht.bound f hδ
  refine ⟨δ,B,hδ,(min_le_right _ _).trans (min_le_left _ _),hB,?_⟩
  filter_upwards [eventually_ge_atTop 2,hc,small_repeats hδ hB.le f,hl δ hδ (min_le_left _ _)]
    with X hx hs he hu r hr h₁
  have hx' : 1 < X := by linarith
  have hv := (hu r hr h₁).trans (ht.compare hB (hb X hx r hr.1))
  have ht' := hs r f (X^δ) hr.1 (h₁.trans (Real.rpow_le_rpow_of_exponent_le hx'.le hβ'))
  have hw := mul_le_mul_of_nonneg_right hd (unit_pos hx' hr.1).le
  linarith only [hv,ht',hw,he r hr.1]
end GLPrime.Mass
end
end

-- PrimeMass.Valley
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Model
variable {F : ℕ → ℝ} {c : ℝ}
def low (σ : ℕ → Prop) (F : ℕ → ℝ) (X w c : ℝ) :=
  (primes (X^2)).filter fun q : ℕ => w < (q:ℝ) ∧ σ q ∧ F q < c
def Scarce (σ : ℕ → Prop) (F : ℕ → ℝ) :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ X : ℝ in atTop,
    ∑ q ∈ low σ F X (X^δ) c, 1/(q:ℝ) ≤ ε
def strong (f : ℕ) (σ : ℕ → Prop) (F : ℕ → ℝ) (X w c : ℝ) (r : ℕ) :=
  (clean f σ X w r).filter fun p => Factors (fun q => c ≤ F q) (co r p)
def weak (f : ℕ) (σ : ℕ → Prop) (F : ℕ → ℝ) (X w c : ℝ) (r : ℕ) :=
  (clean f σ X w r).filter fun p => ¬ Factors (fun q => c ≤ F q) (co r p)
lemma split_clean (f : ℕ) (σ : ℕ → Prop) (F : ℕ → ℝ) (X w c : ℝ) (r : ℕ) :
    amount (strong f σ F X w c r) + amount (weak f σ F X w c r) =
    amount (clean f σ X w r) :=
  sum_filter_add_sum_filter_not _ _ _
lemma weak_cover (hx : 2 ≤ X) (hr : 0 < r) (hp : p ∈ weak f σ F X w c r) :
    ∃ q ∈ low σ F X w c, p ∈ fragment X w (r*q) := by
  obtain ⟨hh,hbad⟩ := mem_filter.mp hp
  obtain ⟨h,hc,_,hσ⟩ := mem_filter.mp hh
  obtain ⟨hb,hv⟩ := mem_filter.mp h
  obtain ⟨hu,_,hd⟩ := mem_filter.mp hb
  unfold Factors at hbad
  push Not at hbad
  obtain ⟨q,hq,hd',ht⟩ := hbad
  have hX := (co_bounds hx hr hu hd).2.trans (zone_upper hx hr)
  refine ⟨q,mem_filter.mpr ⟨(mem_primes (sq_nonneg X)).mpr ⟨hq,?_⟩,hv q hq hd',
    hσ q hq hd',ht⟩,composite_fragment hu hd hc hv hq hd'⟩
  exact (Nat.cast_le.mpr (Nat.le_of_dvd (co_pos hd) hd')).trans hX
lemma weak_bound (hx : 2 ≤ X) (hr : 0 < r) (hC : 0 < C)
    (h : ∀ s : ℕ, 0 < s → amount (fragment X w s) ≤ C * unitSize X s) :
    amount (weak f σ F X w c r) ≤ (∑ q ∈ low σ F X w c, 1/(q:ℝ)) * (2*C*unitSize X r) := by
  refine (amount_cover (U := fun q => fragment X w (r*q)) (fun _ hp => weak_cover hx hr hp)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun q H => ?_
  have hq := primeSet_primes _ q (mem_filter.mp H).1
  refine (h _ (Nat.mul_pos hr hq.pos)).trans ((mul_le_mul_of_nonneg_left
    (unit_mul (by linarith) hr hq) hC.le).trans ?_)
  apply le_of_eq
  ring
def Ample (f : ℕ) (σ : ℕ → Prop) (F : ℕ → ℝ) :=
  ∃ β : ℝ, 0 < β ∧ β ≤ 1/4 ∧ ∀ η : ℝ, 0 < η →
    ∃ δ B c : ℝ, 0 < δ ∧ δ ≤ η ∧ 0 < B ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ᶠ X : ℝ in atTop, ∀ r, Ready f σ r → (r:ℝ) ≤ X^β →
        unitSize X r ≤ B * amount (strong f σ F X (X^δ) c r)
theorem Supply.ample (h : Supply f σ) (hs : Scarce σ F) : Ample f σ F := by
  obtain ⟨β,hβ,hβ',hl⟩ := h
  refine ⟨β,hβ,hβ',?_⟩
  intro η hη
  obtain ⟨δ,B,hδ,hδ',hB,hb⟩ := hl (min η (1/2)) (lt_min hη (by norm_num))
  obtain ⟨C,hC,hc⟩ := fragment_bound hδ (hδ'.trans (min_le_right _ _))
  obtain ⟨c,h₁,h₂,he⟩ := hs δ (1/(4*B*C)) hδ (by positivity)
  refine ⟨δ,2*B,c,hδ,hδ'.trans (min_le_left _ _),by positivity,h₁,h₂,?_⟩
  filter_upwards [hb,hc,he,eventually_ge_atTop 2] with X hh hu ht hx r hr hr'
  have hd := hh r hr hr'
  rw [← split_clean f σ F X (X^δ) c r] at hd
  have hv := unit_pos (by linarith : 1 < X) hr.1
  have hw : B * amount (weak f σ F X (X^δ) c r) ≤ unitSize X r / 2 := by
    refine (mul_le_mul_of_nonneg_left ((weak_bound hx hr.1 hC hu).trans
      (mul_le_mul_of_nonneg_right ht (by positivity))) hB.le).trans ?_
    apply le_of_eq
    field_simp
    norm_num
  linarith only [hw,hd]
end GLPrime.Mass
end
end

-- PrimeMass.Euler
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Euler
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
variable {a b : ℕ → ℝ} {α : ℝ}
def term (a : ℕ → ℝ) (D : Finset ℕ) := ∏ p ∈ D, a p
def full (a : ℕ → ℝ) (P : Finset ℕ) := ∏ p ∈ P, (1 + a p)
def index (D : Finset ℕ) := ∏ p ∈ D, p
def initial (P : Finset ℕ) (Y : ℝ) := P.powerset.filter fun D => (index D:ℝ) ≤ Y
lemma full_eq (a : ℕ → ℝ) (P : Finset ℕ) :
    full a P = ∑ D ∈ P.powerset, term a D := by rw [full,prod_one_add];rfl
lemma term_pos (ha : ∀ p, 0 ≤ a p) (P : Finset ℕ) : 0 ≤ term a P :=
  prod_nonneg fun p _ => ha p
lemma full_pos (ha : ∀ p, 0 ≤ a p) (P : Finset ℕ) : 0 < full a P :=
  prod_pos fun p _ => add_pos_of_pos_of_nonneg one_pos (ha p)
lemma expectation (ha : ∀ p, 0 ≤ a p) (hb : ∀ p, 0 ≤ b p) (P : Finset ℕ) :
    (∑ D ∈ P.powerset, term a D * ∑ p ∈ D, b p) ≤ full a P * ∑ p ∈ P, a p * b p := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have ha' := ha p
    have hh := hb p
    have ht := full_pos ha P
    have he : ∀ D ∈ P.powerset, term a (insert p D) * ∑ q ∈ insert p D, b q =
        a p*b p*term a D + a p*(term a D*∑ q ∈ D, b q) := by
      intro D h
      have hn : p ∉ D := fun hm => hp (mem_powerset.mp h hm)
      rw [term,prod_insert hn,sum_insert hn,term]
      ring
    have hf : full a (insert p P) = (1+a p)*full a P := prod_insert hp
    rw [sum_powerset_insert hp,sum_congr rfl he,sum_add_distrib,← mul_sum,← mul_sum,
      ← full_eq,hf,sum_insert hp]
    have hnn : 0 ≤ a p*(a p*b p*full a P) := by positivity
    linarith only [ih,mul_le_mul_of_nonneg_left ih ha',hnn]
lemma idx_pos (h : OGP.Model.PrimeSet D) : 0 < index D := prod_pos fun p H => (h p H).pos
lemma idx_log (h : OGP.Model.PrimeSet D) :
    log (index D) = ∑ p ∈ D, log p := by
  rw [index,Nat.cast_prod,Real.log_prod]
  exact fun p hp => (Nat.cast_ne_zero.mpr (h p hp).ne_zero)
lemma truncate (hp : OGP.Model.PrimeSet P) (ha : ∀ p, 0 ≤ a p)
    (hy : 1 < Y) (h : (∑ p ∈ P, a p * log p) ≤ log Y/2) :
    full a P / 2 ≤ ∑ D ∈ initial P Y, term a D := by
  let U := P.powerset.filter fun D => ¬ (index D:ℝ) ≤ Y
  have h₁ : (∑ D ∈ U, term a D) * log Y ≤ full a P * (log Y/2) := by
    refine le_trans ?_ ((expectation ha (fun p => Real.log_natCast_nonneg p) P).trans
      (mul_le_mul_of_nonneg_left h (full_pos ha P).le))
    rw [sum_mul]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun D _ _ => mul_nonneg (term_pos ha D)
      (sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
    intro D hD
    obtain ⟨hD',hd⟩ := mem_filter.mp hD
    rw [← idx_log (hp.sub (mem_powerset.mp hD'))]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans hy) (lt_of_not_ge hd).le) (term_pos ha D)
  have h₂ : full a P = (∑ D ∈ initial P Y, term a D) + ∑ D ∈ U, term a D := by
    rw [full_eq,initial]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have h₃ : (∑ D ∈ U, term a D) ≤ full a P / 2 :=
    le_of_mul_le_mul_right (by linarith only [h₁]) (Real.log_pos hy)
  linarith only [h₂,h₃]
lemma log_lower (hx : -(1/2) ≤ x) : x - 2*x^2 ≤ log (1+x) := by
  have hh : 0 < 1+x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [Real.log_inv] at h
  refine le_trans ?_ (show 1 - (1+x)⁻¹ ≤ log (1+x) by linarith)
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ hh]
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1+2*x by linarith)]
def squareMass := ∑' n : ℕ, 1 / (n:ℝ)^2
lemma sq_bound (P : Finset ℕ) : (∑ n ∈ P, 1 / (n:ℝ)^2) ≤ squareMass :=
  (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).sum_le_tsum P
    (fun _ _ => by positivity)
lemma log_prod_lower (ha : ∀ p ∈ P, -(1/2) ≤ a p ∧ |a p| ≤ C/p) :
    (∑ p ∈ P, a p) - 2*C^2*squareMass ≤ log (full a P) := by
  have ht : ∀ p ∈ P, 0 < 1+a p := fun p h => by linarith [(ha p h).1]
  rw [full,Real.log_prod fun p H => (ht p H).ne']
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left (sq_bound P)
    (show 0 ≤ 2*C^2 by positivity)) _).trans ?_
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun p H => le_trans ?_ (log_lower (ha p H).1)
  have hs := pow_le_pow_left₀ (abs_nonneg _) (ha p H).2 2
  rw [sq_abs,div_pow] at hs
  rw [← mul_div_assoc, mul_one, mul_div_assoc]
  linarith only [hs]
end GLPrime.Mass.Euler
end
end

-- PrimeMass.Basket
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Model OGP.Gain.Pairs Euler
variable {F : ℕ → ℝ} {α : ℝ}
def Harmonic (F : ℕ → ℝ) (α : ℝ) :=
  ∃ C : ℝ, ∀ᶠ y : ℝ in atTop, α * center y - C ≤ unionMass F (primes y)
structure Arithmetic (σ : ℕ → Prop) (F : ℕ → ℝ) : Prop where
  nn (n : ℕ) : 0 ≤ F n
  mul : Mult F
  cap : ∃ B : ℝ, 0 < B ∧ ∀ p : ℕ, p.Prime → F p ≤ B
  outside : ∃ M : ℕ, ∀ p : ℕ, M < p → p.Prime → ¬σ p → F p = 0
def ticket (F : ℕ → ℝ) (p : ℕ) := F p / p
def eligible (f : ℕ) (σ : ℕ → Prop) (y : ℝ) :=
  (primes y).filter fun p => p.Coprime f ∧ σ p
lemma Arithmetic.ticket_nn (h : Arithmetic σ F) (p : ℕ) : 0 ≤ ticket F p :=
  div_nonneg (h.nn p) (Nat.cast_nonneg _)
lemma elig_sub (f : ℕ) (σ : ℕ → Prop) (y : ℝ) : eligible f σ y ⊆ primes y :=
  filter_subset _ _
lemma elig_prime (f : ℕ) (σ : ℕ → Prop) (y : ℝ) : PrimeSet (eligible f σ y) :=
  (primeSet_primes y).sub (elig_sub _ _ _)
lemma Arithmetic.effective (h : Arithmetic σ F) (hf : 0 < f) (hm : Harmonic F α) :
    ∃ C : ℝ, ∀ᶠ y : ℝ in atTop,
      α * center y - C ≤ ∑ p ∈ eligible f σ y, ticket F p := by
  obtain ⟨M,hM⟩ := h.outside
  obtain ⟨A,ha⟩ := hm
  refine ⟨A + ∑ p ∈ range (f+M+1), ticket F p,?_⟩
  filter_upwards [ha] with y hy
  have hs := cut y (f+M) h.ticket_nn
  have ht : (∑ p ∈ tail y (f+M), ticket F p) ≤ ∑ p ∈ eligible f σ y, ticket F p := by
    rw [eligible,sum_filter]
    refine le_trans (b := ∑ p ∈ tail y (f+M),
      if p.Coprime f ∧ σ p then ticket F p else 0) ?_
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
    · refine sum_le_sum fun p hp => ?_
      obtain ⟨hv,hg⟩ := mem_filter.mp hp
      have hpr := primeSet_primes _ p hv
      have hc : p.Coprime f := hpr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hf (by omega))
      split
      · exact le_rfl
      next hn => simp [ticket,hM p (by omega) hpr (fun he => hn ⟨hc,he⟩)]
    · intro p _ _
      split
      · exact h.ticket_nn _
      · exact le_rfl
  change α * center y - A ≤ ∑ p ∈ primes y, ticket F p at hy
  linarith only [hy,hs,ht]
lemma Arithmetic.product (h : Arithmetic σ F) (hf : 0 < f) (hm : Harmonic F α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : ℝ in atTop,
      c * log y ^ α ≤ full (ticket F) (eligible f σ y) := by
  obtain ⟨B,_,hb⟩ := h.cap
  obtain ⟨C,hc⟩ := h.effective hf hm
  refine ⟨exp (-C - 2*B^2*squareMass),Real.exp_pos _,?_⟩
  filter_upwards [hc,Real.tendsto_log_atTop.eventually_gt_atTop 0] with y hy hl
  rw [← Real.log_le_log_iff (by positivity) (full_pos h.ticket_nn _),
    Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_rpow hl,← center]
  refine le_trans ?_ (log_prod_lower (C := B) ?_)
  · linarith only [hy]
  intro p H
  have ht := h.ticket_nn p
  rw [abs_of_nonneg ht]
  exact ⟨by linarith,div_le_div_of_nonneg_right (hb _ (elig_prime _ _ _ p H)) (Nat.cast_nonneg _)⟩
lemma Arithmetic.moment (h : Arithmetic σ F) (f : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℝ in atTop,
      (∑ p ∈ eligible f σ y, ticket F p * log p) ≤ C * log y := by
  obtain ⟨B,hB,hb⟩ := h.cap
  obtain ⟨A,_,ha⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensFirst
  refine ⟨B*2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,Real.tendsto_log_atTop.eventually_ge_atTop A] with y hy hl
  calc
    _ ≤ ∑ p ∈ primes y, ticket F p * log p :=
      sum_le_sum_of_subset_of_nonneg (elig_sub _ _ _) fun p _ _ =>
        mul_nonneg (h.ticket_nn _) (Real.log_natCast_nonneg _)
    _ ≤ B * ∑ p ∈ primes y, log p/p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      rw [ticket,div_mul_eq_mul_div,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (hb p (primeSet_primes _ p hp))
        (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    _ ≤ _ := by
      rw [OGP.Model.primes_eq,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (ha y hy)).2,hl]) hB.le
end GLPrime.Mass
end
end

end Ogp01PrimeMassProof
