import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook002Engine
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book003Local, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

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
def squareMass := ∑' n : ℕ, 1 / (n:ℝ)^2
lemma sq_bound (P : Finset ℕ) : (∑ n ∈ P, 1 / (n:ℝ)^2) ≤ squareMass :=
  (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).sum_le_tsum P
    (fun _ _ => by positivity)
end GLPrime.Mass.Euler
end
end

end Ogp01AnglesFixedProof
end SignedDelta
